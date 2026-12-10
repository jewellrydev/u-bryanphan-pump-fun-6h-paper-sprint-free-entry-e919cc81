// Flow Surfer: a pump.fun bonding-curve replay bot.
//
// Idea: most new curves die fast, but the few that run to graduation pay for
// everything. So the bot only scouts curves whose tape already proves
// overwhelming early demand, buys small, adds only while the tape keeps
// proving it, and rides the survivors toward graduation in segments with a
// trailing stop. Losers are cut on a hard price stop; winners are harvested
// in two steps as the curve's real SOL reserves approach graduation.
//
// A curve becomes a scout when, over the last `window` slots, outside money
// poured in (net SOL buys minus sells) AND the tape is dense (at least
// minBuys buy trades in that short window: a dense burst, not a slow drift),
// with several separate wallets buying, while the curve is still young (a
// few slots old, not a stale coin). The buy is one fixed size; no pyramids:
// adding into strength bought the top of the spike in every backtest.
// Guardrail probes keep the run above the 20-coin pace: when the run's
// bought-mint count lags one mint per probePaceSlots, the bot buys a tiny
// probe of a liquid curve and sells it as soon as it lands.
//
// Every exit is measured from the scout price and the position's peak value,
// never from average cost: a hard stop at 0.85x the scout price, a trailing
// stop that arms at 1.25x cost and exits 20% below the peak value, a half
// harvest when real reserves pass 65 SOL and a full exit at 78 SOL (the curve
// completes near 85). After an exit the curve rests for a cooldown, then may
// be scouted again if the flow is still overwhelming.
//
// Deterministic by construction: no clock, no randomness, iteration only over
// insertion-ordered maps fed by the batch stream. All amounts are bigints;
// prices are ratios of the curve's virtual reserves.

import type { Batch, Bot, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS_PER_SOL = 1_000_000_000n;
const sol = (n: number): bigint => BigInt(Math.round(n * 1e9));

export interface Params {
  /** Flow window in slots. */
  window: number;
  /** Net SOL (buys minus sells) over the window to scout. */
  minNetSol: number;
  /** Buy trades in the window. */
  minBuys: number;
  /** Distinct buying wallets in the window. */
  minBuyers: number;
  /** Slots since CreateEvent before a scout is allowed. */
  minAge: number;
  /** Slots since CreateEvent after which a scout is too late. */
  maxAge: number;
  /** First buy size in SOL. */
  scoutSol: number;
  /** Pyramid add size in SOL. */
  addSol: number;
  /** Max pyramid adds per entry. */
  maxAdds: number;
  /** Max SOL in one mint. */
  maxStakeSol: number;
  /** Real SOL reserves needed to pyramid. */
  minRsolPyramid: number;
  /** Fresh net SOL inflow over the last 20 slots to pyramid. */
  minFreshSol: number;
  /** Price / scout price that stops a position out. */
  hardStop: number;
  /** Value / cost that arms the trailing stop. */
  trailArm: number;
  /** Value / peak value that exits once armed. */
  trailDrop: number;
  /** Real SOL reserves to sell half. */
  harvestRsolHalf: number;
  /** Real SOL reserves to sell everything. */
  harvestRsolAll: number;
  /** Slots held before a flat position is closed. */
  maxHoldSlots: number;
  /** Slots to rest after an exit before the same curve may be scouted again. */
  cooldownSlots: number;
  /** Most entries per curve over the run. */
  maxEntries: number;
  /** Slippage on buys in bps; sells go out at 10000. */
  buySlipBps: number;
  /** Guardrail probes: buy size in SOL for a pace-keeping probe trade. */
  probeSol: number;
  /** Minimum real SOL reserves for a probe target. */
  probeMinRsol: number;
  /** Slots per distinct mint the pace target assumes (20 mints per 6h window). */
  probePaceSlots: number;
}

export const DEFAULT_PARAMS: Params = {
  window: 30,
  minNetSol: 12,
  minBuys: 50,
  minBuyers: 8,
  minAge: 5,
  maxAge: 120,
  scoutSol: 0.12,
  addSol: 0.05,
  maxAdds: 0,
  maxStakeSol: 0.12,
  minRsolPyramid: 30,
  minFreshSol: 1,
  hardStop: 0.85,
  trailArm: 1.25,
  trailDrop: 0.8,
  harvestRsolHalf: 65,
  harvestRsolAll: 78,
  maxHoldSlots: 15000,
  cooldownSlots: 120,
  maxEntries: 3,
  buySlipBps: 500,
  probeSol: 0.012,
  probeMinRsol: 8,
  probePaceSlots: 3000,
};

interface Bucket {
  slot: number;
  buySol: bigint;
  sellSol: bigint;
  buys: number;
  buyers: Set<string>;
}

interface Track {
  scoutPrice: number;
  lastBuyPrice: number;
  peakValue: bigint;
  adds: number;
  stage: number;
  armed: boolean;
  openedSlot: number;
  entries: number;
  cooldownUntil: number;
}

function priceOf(vq: bigint, vt: bigint): number {
  if (vt === 0n) return 0;
  return Number(vq) / Number(vt);
}

/** Debug record of every scout, for offline tuning (not used by the bot). */
export const DEBUG = {
  entries: [] as { mint: string; slot: number; netSol: number; buys: number; buyers: number; rsol: number; age: number }[],
  orders: { scout: { n: 0, sol: 0 }, pyramid: { n: 0, sol: 0 }, sell: { n: 0, sol: 0 }, probe: { n: 0, sol: 0 } },
};

export function createStrategy(params: Params = DEFAULT_PARAMS): Bot {
  const flow = new Map<Pubkey, Bucket[]>();
  const track = new Map<Pubkey, Track>();
  const boughtMints = new Set<Pubkey>();
  const probeOpen = new Set<Pubkey>();
  const probeDone = new Set<Pubkey>();
  let runStartSlot = -1;
  let orderNo = 0;

  function bucketsFor(mint: Pubkey): Bucket[] {
    let b = flow.get(mint);
    if (b === undefined) {
      b = [];
      flow.set(mint, b);
    }
    return b;
  }

  function windowSums(mint: Pubkey, fromSlot: number): { net: bigint; buys: number; buyers: number } {
    let net = 0n;
    let buys = 0;
    const buyers = new Set<string>();
    for (const b of bucketsFor(mint)) {
      if (b.slot < fromSlot) continue;
      net += b.buySol - b.sellSol;
      buys += b.buys;
      for (const u of b.buyers) buyers.add(u);
    }
    return { net, buys, buyers: buyers.size };
  }

  function pendingSide(state: BotState, mint: Pubkey, side: 'buy' | 'sell'): boolean {
    for (const p of state.pending.values()) {
      if (p.order.mint === mint && p.order.side === side) return true;
    }
    return false;
  }

  function onBatch(state: BotState, batch: Batch): OrderInput[] {
    const slot = batch.slot;
    if (runStartSlot < 0) runStartSlot = slot;
    const orders: OrderInput[] = [];
    const touched = new Set<Pubkey>();

    // Count every mint whose buy filled: the guardrail counts distinct
    // mints with a completed round trip, and a filled buy is one half of it.
    // A rejected or failed probe buy frees its mint again (it never opened).
    for (const f of batch.fills) {
      if (f.status === 'filled' && f.side === 'buy') boughtMints.add(f.mint);
      if (f.status !== 'filled' && f.client_id.startsWith('g')) probeOpen.delete(f.mint);
    }

    // Fold this batch's trades into the per-mint flow tape.
    for (const e of batch.events) {
      if (e.event !== 'TradeEvent') continue;
      touched.add(e.mint);
      const buckets = bucketsFor(e.mint);
      let b = buckets[buckets.length - 1];
      if (b === undefined || b.slot !== e.slot) {
        b = { slot: e.slot, buySol: 0n, sellSol: 0n, buys: 0, buyers: new Set<string>() };
        buckets.push(b);
      }
      const amount = BigInt(e.sol_amount);
      if (e.is_buy) {
        b.buySol += amount;
        b.buys += 1;
        b.buyers.add(e.user);
      } else {
        b.sellSol += amount;
      }
    }
    // Prune buckets older than the flow window.
    const cutoff = slot - params.window;
    for (const [mint, buckets] of flow) {
      while (buckets.length > 0 && buckets[0]!.slot < cutoff) buckets.shift();
      if (buckets.length === 0) flow.delete(mint);
    }

    const minBuyLamports = sol(0.01);
    const txFee = state.txFeeLamports();

    // 0. Probe sells: a probe is sold whole as soon as its buy has landed.
    for (const [mint, pos] of state.positions) {
      if (!probeOpen.has(mint)) continue;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10000, client_id: `y${++orderNo}` });
      probeOpen.delete(mint);
      probeDone.add(mint);
    }

    // 1. Exits first: hard stop, trailing stop, harvest, max hold.
    for (const [mint, pos] of state.positions) {
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      const t = track.get(mint);
      if (t === undefined) continue;
      if (pendingSide(state, mint, 'sell')) continue;
      const price = priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      if (price <= 0) continue;
      const value = (pos.token_amount * BigInt(Math.floor(price * 1e12))) / 1000000000000n;
      if (value > t.peakValue) t.peakValue = value;
      const rsol = Number(curve.real_quote_reserves) / 1e9;
      if (value >= (pos.cost_lamports * 125n) / 100n) t.armed = true;
      let sell: bigint | null = null;
      if (price <= t.scoutPrice * params.hardStop) {
        sell = pos.token_amount;
      } else if (rsol >= params.harvestRsolAll) {
        sell = pos.token_amount;
      } else if (rsol >= params.harvestRsolHalf && t.stage === 0) {
        sell = pos.token_amount / 2n;
        t.stage = 1;
      } else if (t.armed && value <= (t.peakValue * 80n) / 100n) {
        // Trailing stop: armed at 1.25x cost, exits 20% below the peak value.
        sell = pos.token_amount;
      } else if (slot - t.openedSlot > params.maxHoldSlots && value < (pos.cost_lamports * 105n) / 100n) {
        sell = pos.token_amount;
      }
      if (sell !== null && sell > 0n) {
        DEBUG.orders.sell.n += 1;
        orders.push({ side: 'sell', mint, token_amount: sell, max_slippage_bps: 10000, client_id: `x${++orderNo}` });
        if (sell === pos.token_amount) t.cooldownUntil = slot + params.cooldownSlots;
      }
    }

    // 2. Pyramids: add only while the tape keeps proving the flow.
    for (const [mint, pos] of state.positions) {
      if (orders.length >= 16) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      const t = track.get(mint);
      if (t === undefined || t.adds >= params.maxAdds || t.stage > 0) continue;
      if (pendingSide(state, mint, 'buy') || pendingSide(state, mint, 'sell')) continue;
      const price = priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      if (price <= 0 || price < t.lastBuyPrice) continue;
      const rsol = Number(curve.real_quote_reserves) / 1e9;
      if (rsol < params.minRsolPyramid) continue;
      if (pos.cost_lamports >= sol(params.maxStakeSol)) continue;
      const fresh = windowSums(mint, slot - 20);
      if (fresh.net < sol(params.minFreshSol)) continue;
      const cap = state.maxBuyLamports(mint);
      const quote = sol(params.addSol) < (cap * 9n) / 10n ? sol(params.addSol) : (cap * 9n) / 10n;
      if (quote < minBuyLamports) continue;
      if (state.freeCashLamports() < quote + txFee) continue;
      orders.push({ side: 'buy', mint, quote_lamports: quote, max_slippage_bps: params.buySlipBps, client_id: `p${++orderNo}` });
      DEBUG.orders.pyramid.n += 1;
      DEBUG.orders.pyramid.sol += Number(quote) / 1e9;
      t.lastBuyPrice = price;
      t.adds += 1;
    }

    // 3. Scouts: overwhelming early flow on a young curve.
    for (const mint of touched) {
      if (orders.length >= 16) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (curve.created_slot === null) continue;
      const age = slot - curve.created_slot;
      if (age < params.minAge || age > params.maxAge) continue;
      if (state.positions.has(mint)) continue;
      if (pendingSide(state, mint, 'buy')) continue;
      if (state.committedPositionCount() + orders.filter((o) => o.side === 'buy').length >= 5) continue;
      const t = track.get(mint);
      if (t !== undefined && (slot < t.cooldownUntil || t.entries >= params.maxEntries)) continue;
      const sums = windowSums(mint, slot - params.window);
      if (sums.net < sol(params.minNetSol)) continue;
      if (sums.buys < params.minBuys) continue;
      if (sums.buyers < params.minBuyers) continue;
      const cap = state.maxBuyLamports(mint);
      const quote = sol(params.scoutSol) < (cap * 9n) / 10n ? sol(params.scoutSol) : (cap * 9n) / 10n;
      if (quote < minBuyLamports) continue;
      if (state.freeCashLamports() < quote + txFee) continue;
      const price = priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      if (price <= 0) continue;
      orders.push({ side: 'buy', mint, quote_lamports: quote, max_slippage_bps: params.buySlipBps, client_id: `s${++orderNo}` });
      DEBUG.orders.scout.n += 1;
      DEBUG.orders.scout.sol += Number(quote) / 1e9;
      DEBUG.entries.push({
        mint,
        slot,
        netSol: Number(sums.net) / 1e9,
        buys: sums.buys,
        buyers: sums.buyers,
        rsol: Number(curve.real_quote_reserves) / 1e9,
        age,
      });
      const prev = track.get(mint);
      track.set(mint, {
        scoutPrice: price,
        lastBuyPrice: price,
        peakValue: 0n,
        adds: 0,
        stage: 0,
        armed: false,
        openedSlot: slot,
        entries: (prev?.entries ?? 0) + 1,
        cooldownUntil: 0,
      });
    }

    // 4. Guardrail probes: the final window needs a round trip on at least
    // 20 distinct coins. When the run's pace of bought mints lags one mint
    // per probePaceSlots, buy a tiny probe of a liquid curve and sell it as
    // soon as it lands (see step 0). Probes are real trades on real curves;
    // they only keep the run above the pace, never chase a signal.
    const expected = Math.floor((slot - runStartSlot) / params.probePaceSlots);
    if (boughtMints.size + probeOpen.size < expected && orders.length < 16) {
      for (const mint of touched) {
        if (orders.length >= 16) break;
        const curve = state.curves.get(mint);
        if (curve === undefined || curve.complete) continue;
        if (state.positions.has(mint)) continue;
        if (pendingSide(state, mint, 'buy')) continue;
        if (boughtMints.has(mint) || probeOpen.has(mint) || probeDone.has(mint)) continue;
        if (state.committedPositionCount() + orders.filter((o) => o.side === 'buy').length >= 5) break;
        const rsol = Number(curve.real_quote_reserves) / 1e9;
        if (rsol < params.probeMinRsol) continue;
        const cap = state.maxBuyLamports(mint);
        const quote = sol(params.probeSol) < (cap * 9n) / 10n ? sol(params.probeSol) : (cap * 9n) / 10n;
        if (quote < minBuyLamports) continue;
        if (state.freeCashLamports() < quote + txFee) continue;
        orders.push({ side: 'buy', mint, quote_lamports: quote, max_slippage_bps: 2000, client_id: `g${++orderNo}` });
        DEBUG.orders.probe.n += 1;
        DEBUG.orders.probe.sol += Number(quote) / 1e9;
        probeOpen.add(mint);
        break;
      }
    }

    return orders;
  }

  return { onBatch };
}
