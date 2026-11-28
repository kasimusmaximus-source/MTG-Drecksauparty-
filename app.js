/* Drecksauparty – Turnier-Engine.
   Paarungen (Schweizer System, Jeder gegen jeden, K.-o., Team-Duell, Finale),
   Tabelle mit den offiziellen Magic-Tiebreakern, Spaß-Awards und Ewige Tabelle.
   Reine Logik ohne DOM, damit sie sich in Node testen lässt. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.DSPEngine = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const BYE = '__BYE__';
  const EPS = 1e-9;
  const MAX_PLAYERS = 16;
  const THIRD = 1 / 3;

  /* ---------- Zufall ---------- */
  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6D2B79F5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  function makeRng(seed) { return seed == null ? Math.random : mulberry32(seed); }
  function shuffle(arr, rnd) {
    const a = arr.slice();
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(rnd() * (i + 1));
      const t = a[i]; a[i] = a[j]; a[j] = t;
    }
    return a;
  }
  function randomSeed() { return Math.floor(Math.random() * 2147483646) + 1; }
  function uid(prefix) { return (prefix || 'x') + Math.random().toString(36).slice(2, 9) + Date.now().toString(36).slice(-3); }

  /* ---------- Bits ---------- */
  function popcount(x) {
    x = x - ((x >>> 1) & 0x55555555);
    x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
    return (((x + (x >>> 4)) & 0x0F0F0F0F) * 0x01010101) >>> 24;
  }
  function lowBit(x) { return 31 - Math.clz32(x & -x); }

  function pairKey(a, b) { return a < b ? a + '|' + b : b + '|' + a; }

  /* ---------- Matches ---------- */
  function isBye(m) { return m.b === BYE; }
  function winnerOf(m) {
    if (!m || !m.res) return null;
    if (m.b === BYE) return m.a;
    if (m.res.ga > m.res.gb) return m.a;
    if (m.res.gb > m.res.ga) return m.b;
    return null;
  }
  function loserOf(m) {
    if (!m || !m.res || m.b === BYE) return null;
    const w = winnerOf(m);
    if (!w) return null;
    return w === m.a ? m.b : m.a;
  }
  function roundComplete(r) { return r.matches.every(m => !!m.res); }
  function roundsOfKind(t, kind) { return t.rounds.filter(r => r.kind === kind); }
  function playedSet(t) {
    const s = new Set();
    for (const r of t.rounds) {
      if (r.kind !== 'main') continue;
      for (const m of r.matches) s.add(pairKey(m.a, m.b));
    }
    return s;
  }
  function byeResult(bestOf) { return { ga: bestOf === 1 ? 1 : 2, gb: 0, gd: 0, bye: true }; }

  /* ---------- Tabelle (offizielle Magic-Tiebreaker) ---------- */
  function computeStandings(players, rounds, opts) {
    opts = opts || {};
    const byeGames = opts.bestOf === 1 ? 1 : 2;
    const kinds = opts.kinds || ['main'];
    const upto = opts.upto == null ? Infinity : opts.upto;
    const S = new Map();
    players.forEach(p => S.set(p.id, {
      id: p.id, mp: 0, w: 0, l: 0, d: 0, byes: 0, gw: 0, gl: 0, gd: 0, n: 0,
      opps: [], seed: p.seed || 0, dropped: !!p.dropped, team: p.team || null
    }));
    let count = 0;
    for (const r of rounds) {
      if (kinds.indexOf(r.kind) < 0) continue;
      if (++count > upto) break;
      for (const m of r.matches) {
        if (!m.res) continue;
        const A = S.get(m.a);
        if (m.b === BYE) {
          if (!A) continue;
          A.n++; A.byes++; A.w++; A.mp += 3; A.gw += byeGames;
          continue;
        }
        const B = S.get(m.b);
        if (!A || !B) continue;
        const ga = m.res.ga | 0, gb = m.res.gb | 0, gd = m.res.gd | 0;
        A.n++; B.n++;
        A.gw += ga; A.gl += gb; A.gd += gd;
        B.gw += gb; B.gl += ga; B.gd += gd;
        A.opps.push(m.b); B.opps.push(m.a);
        if (ga > gb) { A.w++; A.mp += 3; B.l++; }
        else if (gb > ga) { B.w++; B.mp += 3; A.l++; }
        else { A.d++; B.d++; A.mp += 1; B.mp += 1; }
      }
    }
    for (const s of S.values()) {
      s.mwp = s.n ? Math.max(THIRD, s.mp / (3 * s.n)) : 0;
      const games = s.gw + s.gl + s.gd;
      s.gwp = games ? Math.max(THIRD, (3 * s.gw + s.gd) / (3 * games)) : 0;
    }
    for (const s of S.values()) {
      const os = s.opps.map(id => S.get(id)).filter(Boolean);
      s.omwp = os.length ? os.reduce((t, o) => t + Math.max(THIRD, o.mwp), 0) / os.length : 0;
      s.ogwp = os.length ? os.reduce((t, o) => t + Math.max(THIRD, o.gwp), 0) / os.length : 0;
    }
    const list = Array.from(S.values()).sort(compareStanding);
    list.forEach((s, i) => { s.rank = i + 1; });
    return list;
  }
  function compareStanding(a, b) {
    if (a.mp !== b.mp) return b.mp - a.mp;
    if (Math.abs(a.omwp - b.omwp) > EPS) return b.omwp - a.omwp;
    if (Math.abs(a.gwp - b.gwp) > EPS) return b.gwp - a.gwp;
    if (Math.abs(a.ogwp - b.ogwp) > EPS) return b.ogwp - a.ogwp;
    return a.seed - b.seed;
  }
  /* Warum steht upper vor lower? null = mehr Punkte, sonst der entscheidende Tiebreaker. */
  function tiebreakReason(upper, lower) {
    if (upper.mp !== lower.mp) return null;
    if (Math.abs(upper.omwp - lower.omwp) > EPS) return 'omwp';
    if (Math.abs(upper.gwp - lower.gwp) > EPS) return 'gwp';
    if (Math.abs(upper.ogwp - lower.ogwp) > EPS) return 'ogwp';
    return 'seed';
  }

  /* ---------- Paarungs-Solver ----------
     Sucht die günstigste perfekte Paarung (Branch & Bound) und prüft per
     Vorausschau, dass danach noch `lookahead` weitere rematch-freie Runden
     möglich sind. So kann man sich nicht in eine Sackgasse paaren. */
  function makeFeasibility(n, budget) {
    const memo = new Map();
    const full = n >= 31 ? -1 : ((1 << n) - 1);
    function feasible(adj, k) {
      if (k <= 0) return true;
      for (let i = 0; i < n; i++) if (popcount(adj[i]) < k) return false;
      const key = k + ':' + adj.join(',');
      const hit = memo.get(key);
      if (hit !== undefined) return hit;
      let ok = false;
      const chosen = [];
      function dfs(mask) {
        if (ok) return;
        if (--budget.nodes < 0) { budget.exhausted = true; ok = true; return; }
        if (mask === 0) {
          const next = adj.slice();
          for (const p of chosen) { next[p[0]] &= ~(1 << p[1]); next[p[1]] &= ~(1 << p[0]); }
          if (feasible(next, k - 1)) ok = true;
          return;
        }
        let bi = -1, bc = 99, m = mask;
        while (m) {
          const i = lowBit(m); m &= m - 1;
          const c = popcount(adj[i] & mask);
          if (c < bc) { bc = c; bi = i; if (c <= 1) break; }
        }
        if (bc === 0) return;
        let opts = adj[bi] & mask & ~(1 << bi);
        while (opts && !ok) {
          const j = lowBit(opts); opts &= opts - 1;
          chosen.push([bi, j]);
          dfs(mask & ~(1 << bi) & ~(1 << j));
          chosen.pop();
        }
      }
      dfs(full);
      if (!budget.exhausted) memo.set(key, ok);
      return ok;
    }
    return feasible;
  }

  function solveMatching(n, adj, cost, lookahead, opts) {
    opts = opts || {};
    const future = opts.future || adj;
    const budget = { nodes: opts.feasBudget || 600000, exhausted: false };
    const feasible = makeFeasibility(n, budget);
    const maxNodes = opts.maxNodes || 2000000;
    let nodes = 0, best = null, bestCost = Infinity;
    const full = (1 << n) - 1;
    const nb = [];
    for (let i = 0; i < n; i++) {
      const l = [];
      for (let j = 0; j < n; j++) if (j !== i && ((adj[i] >> j) & 1)) l.push(j);
      l.sort((x, y) => cost[i][x] - cost[i][y]);
      nb.push(l);
    }
    const pairs = [];
    function lb(mask) {
      let s = 0, m = mask;
      while (m) {
        const i = lowBit(m); m &= m - 1;
        let mn = Infinity;
        for (const j of nb[i]) if ((mask >> j) & 1) { mn = cost[i][j]; break; }
        if (mn === Infinity) return Infinity;
        s += mn;
      }
      return s / 2;
    }
    function dfs(mask, acc) {
      if (++nodes > maxNodes) return;
      if (mask === 0) {
        if (acc < bestCost - 1e-12) {
          let ok = true;
          if (lookahead > 0) {
            const next = future.slice();
            for (const p of pairs) { next[p[0]] &= ~(1 << p[1]); next[p[1]] &= ~(1 << p[0]); }
            ok = feasible(next, lookahead);
          }
          if (ok) { bestCost = acc; best = pairs.map(p => p.slice()); }
        }
        return;
      }
      if (acc + lb(mask) >= bestCost - 1e-12) return;
      let bi = -1, bc = 99, m = mask;
      while (m) {
        const i = lowBit(m); m &= m - 1;
        const c = popcount(adj[i] & mask);
        if (c < bc) { bc = c; bi = i; if (c <= 1) break; }
      }
      if (bc === 0) return;
      for (const j of nb[bi]) {
        if (!((mask >> j) & 1)) continue;
        const nc = acc + cost[bi][j];
        if (nc >= bestCost - 1e-12) break;
        pairs.push([bi, j]);
        dfs(mask & ~(1 << bi) & ~(1 << j), nc);
        pairs.pop();
      }
    }
    dfs(full, 0);
    if (!best) return null;
    return { pairs: best, cost: bestCost, exhausted: budget.exhausted || nodes > maxNodes };
  }

  /* Paart eine Runde im Schweizer System oder Team-Duell.
     mode 'standings': Gleich gegen gleich nach Punkten; 'random': ausgelost.
     Freilos wie offiziell: der Tabellenletzte ohne bisheriges Freilos. */
  function pairGeneric(o) {
    const ids = o.ids, standing = o.standing, played = o.played, mode = o.mode, teamOf = o.teamOf || null;
    const rnd = o.rnd || Math.random;
    const lookahead = Math.max(0, o.lookahead | 0);
    const order = ids.slice().sort((a, b) => standing.get(a).rank - standing.get(b).rank);
    const warnings = [];

    let byeCount = order.length % 2;
    let byeSide = null;
    if (teamOf) {
      const cnt = new Map();
      order.forEach(id => cnt.set(teamOf.get(id), (cnt.get(teamOf.get(id)) || 0) + 1));
      const sides = Array.from(cnt.keys());
      const ca = cnt.get(sides[0]) || 0, cb = sides[1] != null ? cnt.get(sides[1]) : 0;
      byeCount = Math.abs(ca - cb);
      byeSide = ca >= cb ? sides[0] : sides[1];
    }
    const V = order.slice();
    for (let i = 0; i < byeCount; i++) V.push(BYE);
    const n = V.length;
    if (n === 0) return { matches: [], warnings };

    const isB = i => V[i] === BYE;
    function buildAdj(relax) {
      const adj = new Array(n).fill(0);
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
        let ok;
        if (isB(i) && isB(j)) ok = false;
        else if (isB(i) || isB(j)) {
          const p = isB(i) ? V[j] : V[i];
          ok = (!byeSide || teamOf.get(p) === byeSide) && (relax || byeCount > 1 || !played.has(pairKey(p, BYE)));
        } else {
          ok = (!teamOf || teamOf.get(V[i]) !== teamOf.get(V[j])) && (relax || !played.has(pairKey(V[i], V[j])));
        }
        if (ok) { adj[i] |= 1 << j; adj[j] |= 1 << i; }
      }
      return adj;
    }
    const cost = [];
    for (let i = 0; i < n; i++) cost.push(new Array(n).fill(0));
    const noiseScale = mode === 'random' ? 1 : 0.9 / Math.max(1, n / 2);
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      let c = 0;
      if (!isB(i) && !isB(j) && mode !== 'random') {
        const d = standing.get(V[i]).mp - standing.get(V[j]).mp;
        c = d * d;
      }
      c += rnd() * noiseScale;
      cost[i][j] = cost[j][i] = c;
    }

    const adj = buildAdj(false);
    let sol = null;
    const solveWithBye = (k) => {
      if (byeCount !== 1) return solveMatching(n, adj, cost, k, { future: adj });
      const bi = n - 1;
      const cands = order.slice().reverse().filter(id => (adj[V.indexOf(id)] >> bi) & 1);
      for (const c of cands) {
        const ci = V.indexOf(c);
        const now = adj.slice();
        now[bi] = 1 << ci;
        for (let i = 0; i < n - 1; i++) if (i !== ci) now[i] &= ~(1 << bi);
        const s = solveMatching(n, now, cost, k, { future: adj });
        if (s) return s;
      }
      return null;
    };
    for (let k = lookahead; k >= 0 && !sol; k--) {
      sol = solveWithBye(k);
      if (sol && k < lookahead) warnings.push('lookahead');
    }
    if (!sol) {
      // Notfall (z. B. nach Ausstiegen): Rematch nur, wenn es wirklich nicht anders geht.
      const relaxed = buildAdj(true);
      const c2 = cost.map((row, i) => row.map((c, j) => {
        if (i === j) return c;
        if (isB(i) || isB(j)) { const p = isB(i) ? V[j] : V[i]; return c + (played.has(pairKey(p, BYE)) ? 100 : 0); }
        return c + (played.has(pairKey(V[i], V[j])) ? 100 : 0);
      }));
      sol = solveMatching(n, relaxed, c2, 0, {});
      if (sol) warnings.push('rematch');
    }
    if (!sol) return { matches: [], warnings: warnings.concat(['impossible']) };

    const rank = id => (id === BYE ? 9999 : standing.get(id).rank);
    const matches = sol.pairs.map(p => {
      let a = V[p[0]], b = V[p[1]];
      if (a === BYE) { a = b; b = BYE; }
      else if (b !== BYE) {
        if (teamOf) { if (o.teamA && teamOf.get(a) !== o.teamA) { const t = a; a = b; b = t; } }
        else if (rank(b) < rank(a)) { const t = a; a = b; b = t; }
      }
      return { a, b };
    });
    return { matches: orderMatches(matches, standing), warnings };
  }

  function orderMatches(matches, standing) {
    const rank = id => (id === BYE || !standing.get(id) ? 9999 : standing.get(id).rank);
    const real = matches.filter(m => m.b !== BYE).sort((x, y) => Math.min(rank(x.a), rank(x.b)) - Math.min(rank(y.a), rank(y.b)));
    const byes = matches.filter(m => m.b === BYE).sort((x, y) => rank(x.a) - rank(y.a));
    let table = 1;
    return real.map(m => Object.assign({}, m, { table: table++ })).concat(byes.map(m => Object.assign({}, m, { table: null })));
  }

  /* ---------- Jeder gegen jeden (Kreismethode) ---------- */
  function roundRobinSchedule(ids, rnd) {
    const arr = shuffle(ids, rnd || Math.random);
    if (arr.length % 2) arr.push(BYE);
    const n = arr.length;
    const rounds = [];
    const fixed = arr[0];
    let rest = arr.slice(1);
    for (let r = 0; r < n - 1; r++) {
      const cur = [fixed].concat(rest);
      const pairs = [];
      for (let i = 0; i < n / 2; i++) {
        let a = cur[i], b = cur[n - 1 - i];
        if (a === BYE) { a = b; b = BYE; }
        pairs.push([a, b]);
      }
      rounds.push(pairs);
      rest = [rest[rest.length - 1]].concat(rest.slice(0, -1));
    }
    return shuffle(rounds, rnd || Math.random);
  }
  function pairRoundRobin(t, standing) {
    const r = roundsOfKind(t, 'main').length;
    const sched = t.rr[r] || [];
    const active = new Set(t.players.filter(p => !p.dropped).map(p => p.id));
    const out = [];
    for (const pr of sched) {
      const a = pr[0], b = pr[1];
      const aa = active.has(a), bb = b !== BYE && active.has(b);
      if (aa && (b === BYE || bb)) out.push({ a, b });
      else if (aa && b !== BYE && !bb) out.push({ a, b: BYE, walkover: true });
      else if (!aa && bb) out.push({ a: b, b: BYE, walkover: true });
    }
    const swapped = out.map(m => {
      if (m.b !== BYE && standing.get(m.b) && standing.get(m.a) && standing.get(m.b).rank < standing.get(m.a).rank) return Object.assign({}, m, { a: m.b, b: m.a });
      return m;
    });
    return orderMatches(swapped, standing);
  }

  /* ---------- K.-o. ---------- */
  function bracketOrder(P) {
    let o = [1];
    while (o.length < P) {
      const m = o.length * 2 + 1;
      o = o.reduce((acc, s) => acc.concat([s, m - s]), []);
    }
    return o;
  }
  function knockoutSlots(ids, rnd) {
    const seeds = shuffle(ids, rnd || Math.random);
    let P = 1;
    while (P < seeds.length) P *= 2;
    return bracketOrder(P).map(s => (s <= seeds.length ? seeds[s - 1] : BYE));
  }
  function koStageName(bracketMatches) {
    const c = bracketMatches;
    if (c === 1) return 'Finale';
    if (c === 2) return 'Halbfinale';
    if (c === 4) return 'Viertelfinale';
    if (c === 8) return 'Achtelfinale';
    return 'Runde';
  }
  function knockoutNext(t) {
    const ko = roundsOfKind(t, 'ko');
    let matches = [];
    if (!ko.length) {
      const s = t.koSlots;
      for (let i = 0; i < s.length; i += 2) {
        let a = s[i], b = s[i + 1];
        if (a === BYE) { a = b; b = BYE; }
        matches.push({ a, b, slot: i / 2 });
      }
    } else {
      const prev = ko[ko.length - 1].matches.filter(m => !m.third);
      if (prev.length <= 1) return null;
      for (let i = 0; i < prev.length; i += 2) matches.push({ a: winnerOf(prev[i]), b: winnerOf(prev[i + 1]), slot: i / 2 });
      if (t.config.thirdPlace && prev.length === 2) {
        const l1 = loserOf(prev[0]), l2 = loserOf(prev[1]);
        if (l1 && l2) matches.push({ a: l1, b: l2, third: true });
      }
    }
    const bracketCount = matches.filter(m => !m.third).length;
    let table = 1;
    matches = matches.map(m => Object.assign({}, m, { table: m.b === BYE ? null : table++ }));
    return { kind: 'ko', stage: koStageName(bracketCount), matches };
  }

  /* ---------- Finale nach den Vorrunden ---------- */
  function playoffNext(t, standings) {
    const type = t.config.playoff;
    if (!type || type === 'none') return null;
    const po = roundsOfKind(t, 'playoff');
    const active = standings.filter(s => !s.dropped);
    const eff = type === 'top4' && active.length < 4 ? 'top2' : type;
    if (active.length < 2) return null;
    if (!po.length) {
      if (eff === 'top2') return { kind: 'playoff', stage: 'Finale', cut: 2, matches: [{ a: active[0].id, b: active[1].id, table: 1 }] };
      return { kind: 'playoff', stage: 'Halbfinale', cut: 4, matches: [{ a: active[0].id, b: active[3].id, table: 1 }, { a: active[1].id, b: active[2].id, table: 2 }] };
    }
    const first = po[0];
    if (first.cut === 4 && po.length === 1) {
      const m1 = first.matches[0], m2 = first.matches[1];
      const ms = [{ a: winnerOf(m1), b: winnerOf(m2), table: 1 }];
      if (t.config.thirdPlace) ms.push({ a: loserOf(m1), b: loserOf(m2), third: true, table: 2 });
      return { kind: 'playoff', stage: 'Finale', cut: 4, matches: ms };
    }
    return null;
  }

  /* ---------- Rundenplanung ---------- */
  function maxRounds(n) { return n % 2 ? n : Math.max(1, n - 1); }
  function recommendedSwissRounds(n) {
    if (n <= 2) return 1;
    if (n === 3) return 3;
    return Math.min(maxRounds(n), Math.ceil(Math.log2(n)));
  }
  function teamSizes(players) {
    let a = 0, b = 0;
    players.forEach(p => { if (p.team === 'A') a++; else if (p.team === 'B') b++; });
    return [a, b];
  }
  function maxTeamRounds(players) { const s = teamSizes(players); return Math.max(s[0], s[1]); }
  function koRoundCount(n) { let P = 1, r = 0; while (P < n) { P *= 2; r++; } return r; }
  function playoffRoundCount(cfg, n) {
    if (cfg.system !== 'swiss' && cfg.system !== 'roundRobin') return 0;
    if (cfg.playoff === 'top4' && n >= 4) return 2;
    if (cfg.playoff === 'top2' || cfg.playoff === 'top4') return n >= 2 ? 1 : 0;
    return 0;
  }
  function mainRoundTotal(t) {
    const cfg = t.config;
    if (cfg.system === 'roundRobin') return t.rr ? t.rr.length : maxRounds(t.players.length);
    if (cfg.system === 'knockout') return 0;
    return cfg.rounds;
  }
  function totalRounds(cfg, n) {
    if (cfg.system === 'knockout') return koRoundCount(n);
    if (cfg.system === 'roundRobin') return maxRounds(n) + playoffRoundCount(cfg, n);
    if (cfg.system === 'teams') return cfg.rounds;
    return cfg.rounds + playoffRoundCount(cfg, n);
  }
  function standingsFor(t, kinds) {
    return computeStandings(t.players, t.rounds, { bestOf: t.config.bestOf, kinds: kinds || (t.config.system === 'knockout' ? ['ko'] : ['main']) });
  }

  /* Plant die nächste Runde. null = Turnier vorbei. */
  function planNext(t, rnd) {
    rnd = rnd || Math.random;
    const cfg = t.config;
    const last = t.rounds[t.rounds.length - 1];
    if (last && !roundComplete(last)) return null;
    const standings = standingsFor(t);
    const sm = new Map(standings.map(s => [s.id, s]));
    const finalize = (plan) => {
      if (!plan) return null;
      plan.matches = plan.matches.map(m => {
        const out = Object.assign({ id: uid('m'), res: null }, m);
        if (out.b === BYE) out.res = byeResult(cfg.bestOf);
        else if (out.b && dropped(t, out.b) && !dropped(t, out.a)) out.res = { ga: cfg.bestOf === 1 ? 1 : 2, gb: 0, gd: 0, walkover: true };
        else if (dropped(t, out.a) && out.b && !dropped(t, out.b)) out.res = { ga: 0, gb: cfg.bestOf === 1 ? 1 : 2, gd: 0, walkover: true };
        return out;
      });
      plan.warnings = plan.warnings || [];
      return plan;
    };
    if (cfg.system === 'knockout') return finalize(knockoutNext(t));
    const main = roundsOfKind(t, 'main');
    const total = mainRoundTotal(t);
    if (main.length < total) {
      if (cfg.system === 'roundRobin') return finalize({ kind: 'main', matches: pairRoundRobin(t, sm) });
      const active = t.players.filter(p => !p.dropped).map(p => p.id);
      const teamOf = cfg.system === 'teams' ? new Map(t.players.map(p => [p.id, p.team])) : null;
      const r = pairGeneric({
        ids: active, standing: sm, played: playedSet(t), mode: cfg.pairing, teamOf, teamA: 'A',
        lookahead: total - main.length - 1, rnd
      });
      return finalize({ kind: 'main', matches: r.matches, warnings: r.warnings });
    }
    if (cfg.system === 'swiss' || cfg.system === 'roundRobin') return finalize(playoffNext(t, standings));
    return null;
  }
  function dropped(t, id) { const p = t.players.find(x => x.id === id); return !!(p && p.dropped); }

  /* ---------- Endstand ---------- */
  function finalRanking(t) {
    const cfg = t.config;
    if (cfg.system === 'knockout') return koRanking(t);
    const st = standingsFor(t, ['main']);
    const sm = new Map(st.map(s => [s.id, s]));
    let order = st.map(s => s.id);
    const po = roundsOfKind(t, 'playoff');
    if (po.length) {
      const lastPo = po[po.length - 1];
      const fin = lastPo.matches.find(m => !m.third);
      if (fin && fin.res && lastPo.stage === 'Finale') {
        const top = [winnerOf(fin), loserOf(fin)];
        if (po[0].cut === 4) {
          const third = lastPo.matches.find(m => m.third);
          let losers = po[0].matches.map(loserOf).filter(Boolean);
          if (third && third.res) losers = [winnerOf(third), loserOf(third)];
          else losers.sort((a, b) => order.indexOf(a) - order.indexOf(b));
          losers.forEach(id => top.push(id));
        }
        order = top.concat(order.filter(id => top.indexOf(id) < 0));
      }
    }
    return order.map((id, i) => Object.assign({}, sm.get(id), { place: i + 1 }));
  }
  function koRanking(t) {
    const st = standingsFor(t, ['ko']);
    const sm = new Map(st.map(s => [s.id, s]));
    const ko = roundsOfKind(t, 'ko');
    const score = new Map();
    t.players.forEach(p => score.set(p.id, 0));
    ko.forEach((r, ri) => {
      const bracket = r.matches.filter(m => !m.third);
      r.matches.forEach(m => {
        if (m.third) {
          if (m.res) { score.set(winnerOf(m), 1e5 * 3); score.set(loserOf(m), 1e5 * 2.5); }
          return;
        }
        const l = loserOf(m);
        if (l && !(score.get(l) >= 1e5 * 2)) score.set(l, (ri + 1) * 100);
        if (bracket.length === 1 && m.res) { score.set(winnerOf(m), 1e6); score.set(l, 1e5 * 5); }
      });
    });
    const ids = t.players.map(p => p.id);
    ids.sort((a, b) => (score.get(b) - score.get(a)) || ((sm.get(b).gwp - sm.get(a).gwp)) || (sm.get(a).seed - sm.get(b).seed));
    return ids.map((id, i) => Object.assign({}, sm.get(id), { place: i + 1 }));
  }
  function teamScore(t) {
    const out = { A: 0, B: 0, played: 0 };
    for (const r of t.rounds) for (const m of r.matches) {
      if (!m.res || m.b === BYE || m.res.walkover) continue;
      const pa = t.players.find(p => p.id === m.a), pb = t.players.find(p => p.id === m.b);
      if (!pa || !pb) continue;
      out.played++;
      const w = winnerOf(m);
      if (!w) { out[pa.team] += 0.5; out[pb.team] += 0.5; }
      else out[w === m.a ? pa.team : pb.team] += 1;
    }
    return out;
  }

  /* ---------- Spaß-Awards ---------- */
  function computeAwards(t, ranking) {
    const bo3 = t.config.bestOf !== 1;
    const stats = new Map(t.players.map(p => [p.id, { w20: 0, w21: 0, l12: 0, d: 0, gl: 0, m: 0, lost: 0 }]));
    for (const r of t.rounds) for (const m of r.matches) {
      if (!m.res || m.b === BYE || m.res.walkover) continue;
      const A = stats.get(m.a), B = stats.get(m.b);
      if (!A || !B) continue;
      const ga = m.res.ga, gb = m.res.gb;
      A.m++; B.m++; A.gl += gb; B.gl += ga;
      if (ga > gb) {
        B.lost++;
        if (bo3 && gb === 0) A.w20++;
        if (bo3 && gb === 1 && ga === 2) { A.w21++; B.l12++; }
      } else if (gb > ga) {
        A.lost++;
        if (bo3 && ga === 0) B.w20++;
        if (bo3 && ga === 1 && gb === 2) { B.w21++; A.l12++; }
      } else { A.d++; B.d++; }
    }
    const entries = Array.from(stats.entries());
    const top = (key) => {
      let best = 0;
      entries.forEach(e => { best = Math.max(best, e[1][key]); });
      if (best < 1) return null;
      return { ids: entries.filter(e => e[1][key] === best).map(e => e[0]), value: best };
    };
    const awards = [];
    const clean = entries.filter(e => e[1].m >= 2 && e[1].gl === 0).map(e => e[0]);
    if (clean.length) awards.push({ key: 'weste', ids: clean, value: null });
    const undefeated = entries.filter(e => e[1].m >= 2 && e[1].lost === 0 && clean.indexOf(e[0]) < 0).map(e => e[0]);
    if (undefeated.length) awards.push({ key: 'ungeschlagen', ids: undefeated, value: null });
    if (bo3) {
      const a = top('w20'); if (a) awards.push(Object.assign({ key: 'prozess' }, a));
      const b = top('w21'); if (b) awards.push(Object.assign({ key: 'schwein' }, b));
      const c = top('l12'); if (c) awards.push(Object.assign({ key: 'armes' }, c));
    }
    const d = top('d'); if (d) awards.push(Object.assign({ key: 'frieden' }, d));
    const mainCount = roundsOfKind(t, 'main').length;
    if (ranking && mainCount >= 3 && t.config.system !== 'knockout') {
      const after1 = computeStandings(t.players, t.rounds, { bestOf: t.config.bestOf, kinds: ['main'], upto: 1 });
      const r1 = new Map(after1.map(s => [s.id, s.rank]));
      let best = 0;
      const climbs = ranking.map(r => { const c = (r1.get(r.id) || r.place) - r.place; best = Math.max(best, c); return [r.id, c, r1.get(r.id), r.place]; });
      if (best >= 2) {
        const w = climbs.filter(c => c[1] === best);
        awards.push({ key: 'comeback', ids: w.map(c => c[0]), value: best, from: w[0][2], to: w[0][3] });
      }
    }
    return awards;
  }

  /* ---------- Archiv & Ewige Tabelle ---------- */
  function summarize(t) {
    const ranking = finalRanking(t);
    const matches = [];
    for (const r of t.rounds) for (const m of r.matches) {
      if (!m.res || m.b === BYE || m.res.walkover) continue;
      matches.push([m.a, m.b, m.res.ga | 0, m.res.gb | 0]);
    }
    const out = {
      id: t.id, name: t.name, date: t.createdAt, finishedAt: Date.now(),
      system: t.config.system, bestOf: t.config.bestOf, draftType: t.config.draftType,
      players: t.players.map(p => ({ id: p.id, name: p.name, color: p.color })),
      ranking: ranking.map(r => ({ id: r.id, place: r.place, mp: r.mp, w: r.w, l: r.l, d: r.d })),
      matches,
      awards: computeAwards(t, ranking)
    };
    if (t.config.system === 'teams') {
      const s = teamScore(t);
      out.teams = { A: { name: t.teams.A.name, score: s.A }, B: { name: t.teams.B.name, score: s.B } };
    }
    return out;
  }
  function allTime(history) {
    const P = new Map();
    const get = (id, name, color) => {
      if (!P.has(id)) P.set(id, { id, name: name || '?', color: color || null, t: 0, titles: 0, podiums: 0, w: 0, l: 0, d: 0, gw: 0, gl: 0, best: 99 });
      const p = P.get(id);
      if (name) p.name = name;
      if (color) p.color = color;
      return p;
    };
    const h2h = new Map();
    const sorted = history.slice().sort((a, b) => (a.date || 0) - (b.date || 0));
    for (const h of sorted) {
      const names = new Map(h.players.map(p => [p.id, p]));
      h.players.forEach(p => { get(p.id, p.name, p.color).t++; });
      h.ranking.forEach(r => {
        const p = get(r.id);
        if (r.place === 1) p.titles++;
        if (r.place <= 3) p.podiums++;
        p.best = Math.min(p.best, r.place);
      });
      for (const m of h.matches) {
        const a = m[0], b = m[1], ga = m[2], gb = m[3];
        const A = get(a, names.get(a) && names.get(a).name), B = get(b, names.get(b) && names.get(b).name);
        A.gw += ga; A.gl += gb; B.gw += gb; B.gl += ga;
        if (ga > gb) { A.w++; B.l++; } else if (gb > ga) { B.w++; A.l++; } else { A.d++; B.d++; }
        const k = pairKey(a, b);
        if (!h2h.has(k)) h2h.set(k, { a: a < b ? a : b, b: a < b ? b : a, wa: 0, wb: 0, d: 0, n: 0 });
        const e = h2h.get(k);
        e.n++;
        const w = ga > gb ? a : gb > ga ? b : null;
        if (!w) e.d++; else if (w === e.a) e.wa++; else e.wb++;
      }
    }
    const table = Array.from(P.values()).map(p => {
      const n = p.w + p.l + p.d;
      return Object.assign(p, { matches: n, pct: n ? (p.w + 0.5 * p.d) / n : 0 });
    }).sort((x, y) => (y.titles - x.titles) || (y.podiums - x.podiums) || (y.pct - x.pct) || (y.w - x.w) || x.name.localeCompare(y.name, 'de'));
    const rivals = Array.from(h2h.values()).filter(e => e.n >= 2)
      .sort((x, y) => (y.n - x.n) || (Math.abs(x.wa - x.wb) - Math.abs(y.wa - y.wb))).slice(0, 5);
    return { table, rivals, names: P };
  }

  /* ---------- Draft ---------- */
  const PICK_BASE = { 15: 40, 14: 40, 13: 35, 12: 30, 11: 30, 10: 25, 9: 25, 8: 20, 7: 20, 6: 15, 5: 10, 4: 10, 3: 5, 2: 5 };
  function pickTimes(packSize, draftType, pace) {
    const per = draftType === 'pickTwo' ? 2 : 1;
    const factor = (pace === 'relaxed' ? 1.5 : 1) * (per === 2 ? 1.5 : 1);
    const out = [];
    for (let cards = packSize; cards > per; cards -= per) {
      out.push(Math.max(5, Math.round(((PICK_BASE[cards] || 5) * factor) / 5) * 5));
    }
    return out;
  }
  function passDirection(pack) { return pack % 2 === 1 ? 'left' : 'right'; }

  function estimateMinutes(cfg, n) {
    let m = 0;
    if (cfg.draftType === 'sealed') m += 15;
    else {
      const per = pickTimes(cfg.packSize, cfg.draftType, cfg.pickTimer === 'fast' ? 'fast' : 'relaxed').reduce((a, b) => a + b, 0) / 60;
      m += cfg.packs * (per + 3) + 5;
    }
    m += cfg.buildMinutes;
    m += totalRounds(cfg, n) * (cfg.matchMinutes + 8);
    return Math.round(m / 5) * 5;
  }

  /* Sitzplätze: zufällig, bei Team-Duell abwechselnd A/B, optional auf mehrere Tische. */
  function makeSeating(players, tables, rnd, teamMode) {
    rnd = rnd || Math.random;
    const ids = shuffle(players.map(p => p.id), rnd);
    const tcount = Math.max(1, Math.min(tables || 1, Math.floor(ids.length / 2)));
    const groups = [];
    for (let i = 0; i < tcount; i++) groups.push([]);
    if (teamMode) {
      const A = ids.filter(id => players.find(p => p.id === id).team === 'A');
      const B = ids.filter(id => players.find(p => p.id === id).team === 'B');
      const seq = [];
      while (A.length || B.length) { if (A.length) seq.push(A.shift()); if (B.length) seq.push(B.shift()); }
      const per = Math.ceil(seq.length / tcount);
      for (let i = 0; i < tcount; i++) groups[i] = seq.slice(i * per, (i + 1) * per);
      return groups.filter(g => g.length);
    }
    ids.forEach((id, i) => groups[i % tcount].push(id));
    return groups.map(g => shuffle(g, rnd));
  }

  return {
    BYE, MAX_PLAYERS, mulberry32, makeRng, shuffle, randomSeed, uid, pairKey,
    isBye, winnerOf, loserOf, roundComplete, roundsOfKind, playedSet, byeResult,
    computeStandings, compareStanding, tiebreakReason, solveMatching, pairGeneric,
    roundRobinSchedule, pairRoundRobin, bracketOrder, knockoutSlots, knockoutNext, koStageName,
    playoffNext, maxRounds, recommendedSwissRounds, teamSizes, maxTeamRounds, koRoundCount,
    playoffRoundCount, mainRoundTotal, totalRounds, standingsFor, planNext, finalRanking,
    koRanking, teamScore, computeAwards, summarize, allTime, pickTimes, passDirection,
    estimateMinutes, makeSeating
  };
});

;
/* Die Startseite der App als Vorlage. Wird beim Bauen und beim Teilen benutzt,
   damit die veröffentlichte Seite immer exakt gleich aufgebaut ist. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.DSP_SHELL = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';
  return function shell(stateJson, extraHead) {
    const safe = String(stateJson || '').replace(/</g, '\\u003c');
    return '<!DOCTYPE html>\n' +
      '<html lang="de">\n' +
      '<head>\n' +
      '<meta charset="utf-8">\n' +
      '<meta name="viewport" content="width=device-width, initial-scale=1">\n' +
      '<meta name="theme-color" content="#16120e">\n' +
      '<title>MTG Drecksauparty</title>\n' +
      '<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 viewBox=%220 0 40 40%22%3E%3Ccircle cx=%2220%22 cy=%2221%22 r=%2215%22 fill=%22%23ff9fc2%22/%3E%3Cellipse cx=%2220%22 cy=%2225%22 rx=%227%22 ry=%225%22 fill=%22%23e0699a%22/%3E%3Ccircle cx=%2214%22 cy=%2217%22 r=%222%22/%3E%3Ccircle cx=%2226%22 cy=%2217%22 r=%222%22/%3E%3C/svg%3E">\n' +
      '<link rel="preconnect" href="https://fonts.googleapis.com">\n' +
      '<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>\n' +
      '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Cinzel+Decorative:wght@900&family=Cinzel:wght@600;700;900&family=Crimson+Pro:ital,wght@0,400;0,600;0,700;1,400&display=swap">\n' +
      '<link rel="stylesheet" href="style.css">\n' +
      (extraHead || '') +
      '</head>\n' +
      '<body>\n' +
      '<div id="app"><p class="boot">MTG Drecksauparty lädt …</p></div>\n' +
      '<script type="application/json" id="dsp-state">' + safe + '</script>\n' +
      '<script src="app.js"></script>\n' +
      '</body>\n' +
      '</html>\n';
  };
});

;
/* Drecksauparty – Oberfläche, Speicherung und Teilen */
(function () {
  'use strict';
  const E = window.DSPEngine;
  const SHELL = window.DSP_SHELL;
  const BYE = E.BYE;
  const YEAR = new Date().getFullYear();

  /* ===================== Hilfen ===================== */
  const esc = v => String(v == null ? '' : v).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const pctTxt = x => (Math.round(x * 1000) / 10).toLocaleString('de-DE', { minimumFractionDigits: 1, maximumFractionDigits: 1 }) + ' %';
  const clock = ts => new Date(ts).toLocaleTimeString('de-DE', { hour: '2-digit', minute: '2-digit' });
  const dateLong = ts => new Date(ts).toLocaleDateString('de-DE', { day: 'numeric', month: 'long', year: 'numeric' });
  const plural = (n, one, many) => (n === 1 ? one : many);
  function countdown(ms) {
    const s = Math.max(0, Math.ceil(ms / 1000));
    const h = Math.floor(s / 3600), m = Math.floor((s % 3600) / 60), r = s % 60;
    return (h ? h + ':' + String(m).padStart(2, '0') : String(m)) + ':' + String(r).padStart(2, '0');
  }
  function duration(min) {
    const h = Math.floor(min / 60), m = min % 60;
    if (!h) return m + ' Min.';
    return h + ' Std.' + (m ? ' ' + m + ' Min.' : '');
  }
  function label(name) {
    const parts = String(name || '?').trim().split(/\s+/).filter(Boolean);
    if (parts.length > 1) return (Array.from(parts[0])[0] + Array.from(parts[1])[0]).toUpperCase();
    const ch = Array.from(parts[0] || '?');
    return ch[0].toUpperCase() + (ch[1] || '').toLowerCase();
  }
  function trunc(s, n) { const a = Array.from(String(s)); return a.length > n ? a.slice(0, n - 1).join('') + '…' : a.join(''); }
  const safeColor = c => (/^#[0-9a-f]{6}$/i.test(c || '') ? c : '#d9c6b6');
  const ordinal = n => ['ersten', 'zweiten', 'dritten', 'vierten', 'fünften', 'sechsten'][n - 1] || n + '.';
  const withTimeout = (p, ms) => Promise.race([p, new Promise(r => setTimeout(() => r(null), ms))]);

  const store = {
    get(k, d) { try { const v = window.localStorage.getItem(k); return v == null ? d : JSON.parse(v); } catch (e) { return d; } },
    set(k, v) { try { window.localStorage.setItem(k, JSON.stringify(v)); } catch (e) { /* kein Speicher */ } },
    del(k) { try { window.localStorage.removeItem(k); } catch (e) { /* egal */ } }
  };
  const session = {
    get(k) { try { const v = window.sessionStorage.getItem(k); return v ? JSON.parse(v) : null; } catch (e) { return null; } },
    set(k, v) { try { window.sessionStorage.setItem(k, JSON.stringify(v)); } catch (e) { /* egal */ } }
  };

  /* ===================== Konstanten ===================== */
  const COLORS = ['#efe3c0', '#3b82c4', '#3a3140', '#d0453b', '#3f9a5c', '#e0b84f', '#a468c9', '#4fb8bd', '#e98a3c', '#ff8fb8', '#8fa66b', '#c7a27a', '#7f9bd6', '#9c3b4b', '#9bd3b0', '#c9c3d6'];
  function inkFor(c) {
    const m = /^#([0-9a-f]{2})([0-9a-f]{2})([0-9a-f]{2})$/i.exec(c || '');
    if (!m) return '#1d150c';
    const lin = [m[1], m[2], m[3]].map(h => { const v = parseInt(h, 16) / 255; return v <= 0.03928 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4); });
    return 0.2126 * lin[0] + 0.7152 * lin[1] + 0.0722 * lin[2] > 0.18 ? '#1d150c' : '#f6eedd';
  }
  function shade(c, k) {
    const m = /^#([0-9a-f]{2})([0-9a-f]{2})([0-9a-f]{2})$/i.exec(c || '');
    if (!m) return '#000000';
    return '#' + [m[1], m[2], m[3]].map(h => Math.round(parseInt(h, 16) * k).toString(16).padStart(2, '0')).join('');
  }
  const SAMPLE = ['Anna', 'Ben', 'Carla', 'Deniz', 'Emil', 'Fiona', 'Gregor', 'Hanna'];
  const SYSTEM_NAME = { swiss: 'Schweizer System', roundRobin: 'Jeder gegen jeden', knockout: 'K.-o.-System', teams: 'Team-Duell' };
  const DRAFT_NAME = { classic: 'Klassischer Draft', pickTwo: 'Pick-Two-Draft', sealed: 'Sealed' };
  const AWARDS = {
    weste: { title: 'Saubere Weste', rule: () => 'Kein einziges Spiel verloren.', flavor: 'Für eine Drecksau erstaunlich sauber.' },
    ungeschlagen: { title: 'Ungeschlagen', rule: () => 'Kein Match verloren.', flavor: 'Niemand hat diese Sau zu Fall gebracht.' },
    prozess: { title: 'Kurzer Prozess', rule: a => 'Die meisten 2:0-Siege (' + a.value + ').', flavor: 'Zwei Spiele, kein Erbarmen.' },
    schwein: { title: 'Schwein gehabt', rule: a => 'Die meisten knappen 2:1-Siege (' + a.value + ').', flavor: 'Manchmal reicht das richtige Topdeck.' },
    armes: { title: 'Armes Schwein', rule: a => 'Die meisten knappen 1:2-Niederlagen (' + a.value + ').', flavor: 'So nah dran. Nächstes Jahr bestimmt.' },
    frieden: { title: 'Friedensstifter', rule: a => 'Die meisten Unentschieden (' + a.value + ').', flavor: 'Wer nicht verliert, hat irgendwie auch gewonnen.' },
    comeback: { title: 'Aufholjagd', rule: a => 'Nach Runde 1 auf Platz ' + a.from + ', am Ende auf Platz ' + a.to + '.', flavor: 'Aus der Suhle aufs Treppchen.' }
  };

  /* ===================== Zustand ===================== */
  function emptyState() { return { v: 1, rev: 0, updatedAt: 0, subtitle: 'Booster Draft', roster: [], current: null, history: [], pastChampions: [] }; }
  function normalize(s) {
    const o = Object.assign(emptyState(), s || {});
    o.roster = Array.isArray(o.roster) ? o.roster : [];
    o.history = Array.isArray(o.history) ? o.history : [];
    o.pastChampions = Array.isArray(o.pastChampions) ? o.pastChampions : [];
    return o;
  }
  let S = emptyState();
  let published = null;
  const prefs = Object.assign({ sound: true, voice: true, wake: true, share: true, me: null }, store.get('dsp:prefs', {}));
  const savePrefs = () => store.set('dsp:prefs', prefs);
  const ui = { tab: 'live', setup: null, sheet: null, confirm: null, toast: null };
  const pf = {
    bridge: !!(window.claude && typeof window.claude.use === 'function'),
    art: null, tts: null, dl: null, mode: store.get('dsp:mode', 'files'),
    status: 'idle', publishedRev: 0, last: 0, error: '', detecting: true, unshared: false,
    link: false, shareCode: null, shareRev: -1
  };
  const STANDALONE = !pf.bridge;
  let role = 'pending';
  const isHost = () => role === 'host';

  function player(id) {
    const t = S.current;
    const p = (t && t.players.find(x => x.id === id)) || S.roster.find(x => x.id === id);
    return p || { id, name: '?', color: '#a08a7b' };
  }

  /* ===================== Laden ===================== */
  function readEmbedded() {
    try {
      const el = document.getElementById('dsp-state');
      const txt = el && el.textContent.trim();
      if (!txt) return null;
      const s = JSON.parse(txt);
      return s && s.v ? s : null;
    } catch (e) { return null; }
  }
  async function readFile() {
    try {
      const r = await fetch('data/state.json', { cache: 'no-store' });
      if (!r.ok) return null;
      const j = await r.json();
      return j && j.v ? j : null;
    } catch (e) { return null; }
  }
  function newest() {
    const c = Array.from(arguments).filter(x => x && x.v);
    c.sort((a, b) => (b.rev - a.rev) || ((b.updatedAt || 0) - (a.updatedAt || 0)));
    return c[0] || null;
  }
  function adoptLocal() {
    const local = store.get('dsp:state', null);
    if (local && local.v && local.rev > S.rev) {
      S = normalize(local);
      pf.unshared = true;
    }
  }

  async function start(hot) {
    const linkCode = STANDALONE && /^#s=/.test(location.hash) ? location.hash.slice(3) : null;
    if (linkCode) {
      const snap = await decodeSnapshot(linkCode);
      if (snap) {
        S = normalize(snap); published = snap; pf.link = true; pf.detecting = false; role = 'viewer';
        restoreUi(hot); render(); setInterval(tick, 250);
        window.addEventListener('hashchange', () => location.reload());
        return;
      }
      ui.toast = { text: 'Der geteilte Link ist unvollständig. Lass ihn dir bitte nochmal schicken.', until: Date.now() + 6000 };
    }
    const file = STANDALONE ? null : await withTimeout(readFile(), 2500);
    published = newest(readEmbedded(), file);
    S = normalize(published ? JSON.parse(JSON.stringify(published)) : emptyState());
    pf.publishedRev = published ? published.rev : 0;
    if (!pf.bridge) {
      role = 'host'; pf.mode = 'off'; pf.status = 'local'; pf.detecting = false;
      adoptLocal();
    } else if (store.get('dsp:wasHost', false) || store.get('dsp:localHost', false)) {
      role = 'host';
      adoptLocal();
      if (store.get('dsp:localHost', false)) { pf.mode = 'off'; pf.status = 'local'; }
    } else {
      role = 'pending';
      setTimeout(() => { if (role === 'pending') { role = 'viewer'; render(); } }, 4000);
    }
    if (isHost() && !S.current) {
      const su = store.get('dsp:setup', null);
      if (su && su.cfg) ui.setup = su;
    }
    restoreUi(hot);
    render();
    if (pf.bridge) detect();
    else {
      window.addEventListener('hashchange', () => { if (/^#s=/.test(location.hash)) location.reload(); });
      registerSW();
      refreshShareCode();
    }
    setInterval(tick, 250);
    document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'visible') { wakeCheck(); tick(); } });
  }

  async function detect() {
    let user = null, art = null;
    try {
      const res = await Promise.all([window.claude.use('user'), window.claude.use('artifact')]);
      user = res[0]; art = res[1];
    } catch (e) { /* keine Fähigkeiten */ }
    pf.art = art;
    let canEdit = false;
    if (user) { try { canEdit = !!(await user.canEdit()); } catch (e) { canEdit = false; } }
    pf.detecting = false;
    if (canEdit) {
      const was = isHost();
      role = 'host';
      store.set('dsp:wasHost', true);
      if (!was) {
        adoptLocal();
        const su = store.get('dsp:setup', null);
        if (!S.current && su && su.cfg) ui.setup = su;
      }
      if (!art) { pf.mode = 'off'; pf.status = 'local'; }
      else if (store.get('dsp:localHost', false)) { pf.mode = 'off'; pf.status = 'local'; }
      else { if (pf.mode === 'off') pf.mode = 'files'; pf.status = S.rev > pf.publishedRev ? 'pending' : 'saved'; }
    } else if (!store.get('dsp:localHost', false)) {
      if (isHost()) S = normalize(published ? JSON.parse(JSON.stringify(published)) : emptyState());
      role = 'viewer';
      store.del('dsp:wasHost');
    }
    render();
    window.claude.use('tts').then(t => { pf.tts = t; }).catch(() => { });
    window.claude.use('downloads').then(d => { pf.dl = d; if (ui.sheet || (S.current && S.current.phase === 'ceremony')) render(); }).catch(() => { });
  }

  /* ===================== Teilen per Link (Version ohne Claude) ===================== */
  function b64url(bytes) {
    let bin = '';
    for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
    return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  }
  function unb64url(str) {
    let b = str.replace(/-/g, '+').replace(/_/g, '/');
    while (b.length % 4) b += '=';
    const bin = atob(b), out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  async function deflate(str) { return new Uint8Array(await new Response(new Blob([str]).stream().pipeThrough(new CompressionStream('deflate-raw'))).arrayBuffer()); }
  async function inflate(bytes) { return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'))).text(); }
  function snapshotOf(st) {
    const t = st.current ? JSON.parse(JSON.stringify(st.current)) : null;
    if (t) { delete t.rr; delete t.koSlots; t.rounds.forEach(r => { delete r.warnings; delete r.createdAt; r.matches.forEach(m => { delete m.id; delete m.slot; }); }); }
    return { v: 1, rev: st.rev, updatedAt: Date.now(), subtitle: st.subtitle, roster: [], current: t, history: [], pastChampions: championsList().slice(0, 12).map(c => ({ year: c.year, name: c.name, note: c.note })) };
  }
  async function encodeSnapshot(st) {
    const json = JSON.stringify(snapshotOf(st));
    try { if (window.CompressionStream) return 'z' + b64url(await deflate(json)); } catch (e) { /* ohne Kompression */ }
    return 'j' + b64url(new TextEncoder().encode(json));
  }
  async function decodeSnapshot(code) {
    try {
      const bytes = unb64url(code.slice(1));
      const json = code[0] === 'z' ? await inflate(bytes) : new TextDecoder().decode(bytes);
      const st = JSON.parse(json);
      return st && st.v ? st : null;
    } catch (e) { return null; }
  }
  let shareTimer = null;
  function refreshShareCode() {
    if (!STANDALONE || !isHost() || !S.current) return;
    clearTimeout(shareTimer);
    shareTimer = setTimeout(async () => {
      const rev = S.rev;
      try { const code = await encodeSnapshot(S); if (rev === S.rev) { pf.shareCode = code; pf.shareRev = rev; } } catch (e) { /* beim Teilen nochmal */ }
    }, 120);
  }
  function shareText(t) {
    const head = 'MTG Drecksauparty: ';
    if (t.phase === 'seating') return head + 'Der Sitzplan steht. Öffne den Link und tippe deinen Namen an.';
    if (t.phase === 'draft') return head + 'Draft läuft, Pack ' + t.draft.pack + ' geht nach ' + (E.passDirection(t.draft.pack) === 'left' ? 'links' : 'rechts') + '.';
    if (t.phase === 'build') return head + 'Der Deckbau läuft.';
    if (t.phase === 'rounds') {
      const r = t.rounds[t.rounds.length - 1];
      const lines = [head + roundTitle(t, r).main + ' ist ausgelost.'];
      r.matches.forEach(m => lines.push(m.b === BYE ? player(m.a).name + (m.walkover ? ' gewinnt kampflos' : ' hat spielfrei') : (m.third ? 'Platz 3' : 'Tisch ' + m.table) + ': ' + player(m.a).name + ' gegen ' + player(m.b).name + (m.res ? ' (' + m.res.ga + ':' + m.res.gb + ')' : '')));
      return lines.join('\n');
    }
    if (t.phase === 'ceremony') return head + 'Die Goldene Sau ' + new Date(t.createdAt).getFullYear() + ' geht an ' + player(E.finalRanking(t)[0].id).name + '! Endstand und Awards im Link.';
    return head + 'Der aktuelle Stand steht im Link.';
  }
  async function shareLink() {
    const t = S.current;
    if (!t) return;
    let code = pf.shareRev === S.rev ? pf.shareCode : null;
    if (!code) { try { code = await encodeSnapshot(S); } catch (e) { toast('Teilen ging gerade nicht.'); return; } }
    const text = shareText(t), url = location.origin + location.pathname + '#s=' + code;
    if (navigator.share) {
      try { await navigator.share({ title: 'MTG Drecksauparty', text, url }); return; }
      catch (e) { if (e && e.name === 'AbortError') return; }
    }
    try { await navigator.clipboard.writeText(text + '\n' + url); toast('Link kopiert. Füge ihn in eure Gruppe ein.'); return; } catch (e) { /* weiter */ }
    ui.sheet = { type: 'text', title: 'Stand teilen', hint: 'Kopiere Text und Link und schick beides in eure Gruppe.', text: text + '\n' + url };
    render();
  }
  async function saveBlob(blob, filename) {
    if (pf.dl) {
      try { await pf.dl.save({ filename, data: blob }); toast('Gespeichert.'); }
      catch (e) { if (!(e && (e.code === 'declined' || e.code === 'rate_limited'))) toast('Speichern ging hier nicht.'); }
      return;
    }
    try {
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = url; a.download = filename; a.rel = 'noopener';
      document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(url), 15000);
      toast('Gespeichert.');
    } catch (e) { toast('Speichern ging hier nicht.'); }
  }
  function registerSW() {
    if (!('serviceWorker' in navigator) || !document.querySelector('link[rel="manifest"]')) return;
    if (location.protocol !== 'https:' && location.hostname !== 'localhost') return;
    window.addEventListener('load', () => { navigator.serviceWorker.register('sw.js').catch(() => { /* ohne Offline-Modus */ }); });
  }
  let persistAsked = false;

  /* ===================== Speichern & Teilen ===================== */
  let pubTimer = null, lastTouch = 0, retried = false;
  document.addEventListener('pointerdown', () => { lastTouch = Date.now(); }, true);
  document.addEventListener('keydown', () => { lastTouch = Date.now(); }, true);

  function commit(fn, opt) {
    if (!isHost()) return;
    fn(S);
    S.rev = (S.rev || 0) + 1;
    S.updatedAt = Date.now();
    store.set('dsp:state', S);
    render();
    if (STANDALONE) {
      refreshShareCode();
      if (!persistAsked) { persistAsked = true; try { if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => { }); } catch (e) { /* egal */ } }
      return;
    }
    if (!(opt && opt.local)) schedulePublish(opt && opt.delay);
  }
  const canShare = () => isHost() && prefs.share && pf.art && pf.mode !== 'off';
  function schedulePublish(delay) {
    if (!canShare()) { updateStatus(); return; }
    clearTimeout(pubTimer);
    if (S.rev > pf.publishedRev) pf.status = 'pending';
    updateStatus();
    pubTimer = setTimeout(() => publishNow(false), delay == null ? 2200 : delay);
  }
  function busyForReload() {
    const a = document.activeElement;
    return Date.now() - lastTouch < 3500 || ui.sheet || ui.confirm || (a && /INPUT|TEXTAREA|SELECT/.test(a.tagName));
  }
  async function publishNow(force) {
    clearTimeout(pubTimer);
    if (!canShare()) { updateStatus(); return; }
    if (S.rev <= pf.publishedRev) { pf.status = 'saved'; pf.unshared = false; updateStatus(); return; }
    if (!force && pf.mode === 'html' && busyForReload()) { pubTimer = setTimeout(() => publishNow(false), 1500); return; }
    pf.status = 'busy'; updateStatus();
    const rev = S.rev;
    const json = JSON.stringify(S);
    try {
      if (pf.mode === 'files') {
        try {
          await pf.art.publish({ 'data/state.json': json });
          published = JSON.parse(json);
          return publishedOk(rev);
        } catch (e) {
          const c = e && e.code;
          if (c === 'capability_disabled' || c === 'capability_removed' || c === 'invalid_content' || c === 'transform_error' || c === 'read_only_path') {
            pf.mode = 'html'; store.set('dsp:mode', 'html');
            if (!force && busyForReload()) { pubTimer = setTimeout(() => publishNow(false), 1500); pf.status = 'pending'; updateStatus(); return; }
          } else throw e;
        }
      }
      stashUi();
      await pf.art.publish(SHELL(json));
      published = JSON.parse(json);
      publishedOk(rev);
    } catch (e) { publishFailed(e); }
  }
  function publishedOk(rev) {
    pf.publishedRev = Math.max(pf.publishedRev, rev);
    pf.last = Date.now(); retried = false; pf.unshared = false; pf.error = '';
    pf.status = S.rev > pf.publishedRev ? 'pending' : 'saved';
    updateStatus();
    if (S.rev > pf.publishedRev) schedulePublish();
  }
  function publishFailed(e) {
    const c = e && e.code;
    if (c === 'conflict') { pf.status = 'busy'; updateStatus(); return; }
    if (c === 'rate_limited') { pf.status = 'pending'; updateStatus(); pubTimer = setTimeout(() => publishNow(false), 20000); return; }
    if (['not_writer', 'not_granted', 'not_declared', 'consent_required', 'capability_disabled', 'capability_removed'].indexOf(c) >= 0) {
      pf.mode = 'off'; pf.status = 'blocked';
      pf.error = 'Teilen klappt hier nicht. Die App läuft weiter, aber nur auf diesem Gerät.';
      updateStatus(); render(); return;
    }
    if (c === 'too_large') { pf.status = 'error'; pf.error = 'Der Spielstand ist zu groß zum Teilen.'; updateStatus(); return; }
    if (!retried) { retried = true; pf.status = 'pending'; updateStatus(); pubTimer = setTimeout(() => publishNow(false), 2500 + Math.random() * 3000); return; }
    pf.status = 'error'; pf.error = 'Teilen hat gerade nicht geklappt.'; updateStatus(); render();
  }
  function statusInfo() {
    if (!isHost()) {
      if (role === 'pending') return { cls: 'busy', txt: 'Verbinde …' };
      return { cls: '', txt: S.updatedAt ? 'Stand ' + clock(S.updatedAt) : 'Zuschauer' };
    }
    if (pf.detecting && pf.bridge) return { cls: 'busy', txt: 'Verbinde …' };
    if (!pf.art || pf.mode === 'off') return { cls: pf.status === 'blocked' ? 'warn' : '', txt: 'Nur hier' };
    if (!prefs.share) return { cls: '', txt: 'Teilen aus' };
    if (pf.status === 'busy') return { cls: 'busy', txt: 'Teilt …' };
    if (pf.status === 'pending') return { cls: 'busy', txt: 'Gleich geteilt' };
    if (pf.status === 'error') return { cls: 'warn', txt: 'Nicht geteilt' };
    return { cls: 'ok', txt: 'Live' };
  }
  function updateStatus() {
    const el = document.getElementById('status');
    if (!el) return;
    const s = statusInfo();
    el.className = 'status ' + s.cls;
    el.querySelector('span').textContent = s.txt;
  }

  /* Ansichtszustand über ein Neuladen nach dem Teilen retten */
  function uiSnapshot() { return { tab: ui.tab, setup: ui.setup, y: window.scrollY, ts: Date.now() }; }
  function stashUi() { session.set('dsp:ui', uiSnapshot()); }
  let restoreY = null;
  function restoreUi(hot) {
    const snap = hot && hot.ts ? hot : session.get('dsp:ui');
    if (snap && Date.now() - (snap.ts || 0) < 120000) {
      ui.tab = snap.tab || 'live';
      if (snap.setup && isHost() && !S.current) ui.setup = snap.setup;
      restoreY = snap.y || 0;
    }
  }
  const saveSetup = () => store.set('dsp:setup', ui.setup);

  /* ===================== Ton, Stimme, Bildschirm ===================== */
  const audio = {
    ctx: null,
    unlock() {
      try {
        if (!this.ctx) { const C = window.AudioContext || window.webkitAudioContext; if (C) this.ctx = new C(); }
        if (this.ctx && this.ctx.state === 'suspended') this.ctx.resume();
      } catch (e) { /* kein Ton */ }
    },
    beep(freq, dur, vol, when, type) {
      if (!prefs.sound || !this.ctx || this.ctx.state !== 'running') return;
      try {
        const t0 = this.ctx.currentTime + (when || 0);
        const o = this.ctx.createOscillator(), g = this.ctx.createGain();
        o.type = type || 'sine'; o.frequency.value = freq;
        g.gain.setValueAtTime(0.0001, t0);
        g.gain.exponentialRampToValueAtTime(vol || 0.25, t0 + 0.015);
        g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
        o.connect(g); g.connect(this.ctx.destination);
        o.start(t0); o.stop(t0 + dur + 0.05);
      } catch (e) { /* egal */ }
    },
    alarm() { [0, 0.22, 0.44, 0.9, 1.12, 1.34].forEach((w, i) => this.beep(i % 3 === 2 ? 1175 : 880, 0.18, 0.35, w)); },
    oink() {
      if (!prefs.sound || !this.ctx || this.ctx.state !== 'running') return;
      try {
        [0, 0.28].forEach(w => {
          const t0 = this.ctx.currentTime + w;
          const o = this.ctx.createOscillator(), f = this.ctx.createBiquadFilter(), g = this.ctx.createGain();
          o.type = 'sawtooth'; o.frequency.setValueAtTime(260, t0); o.frequency.exponentialRampToValueAtTime(120, t0 + 0.22);
          f.type = 'lowpass'; f.frequency.value = 900; f.Q.value = 6;
          g.gain.setValueAtTime(0.0001, t0); g.gain.exponentialRampToValueAtTime(0.3, t0 + 0.03); g.gain.exponentialRampToValueAtTime(0.0001, t0 + 0.24);
          o.connect(f); f.connect(g); g.connect(this.ctx.destination); o.start(t0); o.stop(t0 + 0.3);
        });
      } catch (e) { /* egal */ }
    }
  };
  function vibrate(ms) { try { if (navigator.vibrate) navigator.vibrate(ms); } catch (e) { /* egal */ } }
  const voiceAvailable = () => !!pf.tts || ('speechSynthesis' in window);
  async function say(text, force) {
    if (!prefs.voice && !force) return;
    if (pf.tts) {
      try { await pf.tts.speak(text, { language: 'de' }); return; } catch (e) { if (e && (e.code === 'not_granted' || e.code === 'unavailable')) pf.tts = null; else if (e && e.code !== 'busy') return; }
    }
    try {
      if (!('speechSynthesis' in window)) return;
      const u = new SpeechSynthesisUtterance(text);
      u.lang = 'de-DE';
      const v = window.speechSynthesis.getVoices().find(x => /^de/i.test(x.lang));
      if (v) u.voice = v;
      window.speechSynthesis.cancel();
      window.speechSynthesis.speak(u);
    } catch (e) { /* keine Stimme */ }
  }
  let wakeLock = null;
  async function wakeCheck() {
    const t = S.current;
    const want = isHost() && prefs.wake && t && document.visibilityState === 'visible' && anyTimerRunning(t);
    try {
      if (want && !wakeLock && navigator.wakeLock) {
        wakeLock = await navigator.wakeLock.request('screen');
        wakeLock.addEventListener('release', () => { wakeLock = null; });
      } else if (!want && wakeLock) { await wakeLock.release(); wakeLock = null; }
    } catch (e) { wakeLock = null; }
  }
  function anyTimerRunning(t) {
    if (t.phase === 'build' && t.build && t.build.endsAt) return true;
    if (t.phase === 'rounds') { const r = t.rounds[t.rounds.length - 1]; if (r && r.timer && r.timer.endsAt) return true; }
    if (t.phase === 'draft') { const p = store.get('dsp:pick', null); if (p && p.running) return true; }
    return false;
  }

  /* ===================== Timer ===================== */
  function newTimer(minutes) { return { minutes, total: minutes * 60000, endsAt: null, left: null, started: false }; }
  function timerRemaining(tm, now) { if (!tm) return 0; if (tm.endsAt) return tm.endsAt - (now || Date.now()); if (tm.left != null) return tm.left; return tm.total || tm.minutes * 60000; }
  function timerOp(tm, op) {
    const now = Date.now();
    if (op === 'start') { tm.endsAt = now + Math.max(0, timerRemaining(tm, now)); tm.left = null; tm.started = true; }
    else if (op === 'pause') { tm.left = Math.max(0, tm.endsAt - now); tm.endsAt = null; }
    else if (op === 'add') { tm.total += 300000; if (tm.endsAt) tm.endsAt = Math.max(tm.endsAt, now) + 300000; else tm.left = Math.max(0, timerRemaining(tm, now)) + 300000; }
    else if (op === 'reset') { tm.endsAt = null; tm.left = null; tm.started = false; tm.total = tm.minutes * 60000; }
  }
  const fired = new Set(session.get('dsp:fired') || []);
  function markFired(k) { fired.add(k); session.set('dsp:fired', Array.from(fired).slice(-60)); }

  function tick() {
    const t = S.current;
    if (!t) return;
    const now = Date.now();
    if (t.phase === 'build' && t.build) paintTimer('build', t.build, now);
    if (t.phase === 'rounds') { const r = t.rounds[t.rounds.length - 1]; if (r && r.timer) paintTimer('round', r.timer, now); }
    if (t.phase === 'draft' && t.config.pickTimer !== 'off' && isHost()) pickTick(t, now);
  }
  function paintTimer(key, tm, now) {
    const rem = timerRemaining(tm, now);
    const total = Math.max(1, tm.total || tm.minutes * 60000);
    document.querySelectorAll('[data-countdown="' + key + '"]').forEach(el => {
      const txt = countdown(rem);
      if (el.textContent !== txt) el.textContent = txt;
      el.classList.toggle('over', !!tm.endsAt && rem <= 0);
      el.classList.toggle('idle', !tm.endsAt);
    });
    document.querySelectorAll('[data-bar="' + key + '"]').forEach(el => { el.style.width = clamp(100 * (1 - rem / total), 0, 100).toFixed(2) + '%'; });
    if (tm.endsAt && rem <= 0) {
      const k = key + ':' + tm.endsAt;
      if (!fired.has(k)) {
        markFired(k);
        if (isHost() && Date.now() - tm.endsAt < 60000) timeUp(key);
        render();
      }
    }
  }
  function timeUp(key) {
    audio.alarm(); vibrate([300, 120, 300]);
    if (key === 'round') say('Die Zeit ist um. Der aktive Spieler beendet seinen Zug, danach folgen noch fünf Züge.');
    if (key === 'build') say('Die Deckbau-Zeit ist um. Gleich wird ausgelost.');
  }

  /* Pick-Timer läuft nur auf dem Gerät des Turnierleiters */
  function pickState(t) {
    const times = E.pickTimes(t.config.packSize, t.config.draftType, t.config.pickTimer);
    let p = store.get('dsp:pick', null);
    if (!p || p.tid !== t.id || p.pack !== t.draft.pack) {
      p = { tid: t.id, pack: t.draft.pack, idx: 0, running: false, endsAt: 0, left: times[0] * 1000, started: false, beep: null };
      store.set('dsp:pick', p);
    }
    return { p, times };
  }
  function pickTick(t, now) {
    const st = pickState(t), p = st.p, times = st.times;
    if (p.running) {
      const rem = p.endsAt - now;
      const sec = Math.ceil(rem / 1000);
      if (sec <= 3 && sec >= 1 && p.beep !== sec) { p.beep = sec; store.set('dsp:pick', p); audio.beep(660, 0.08, 0.2); }
      if (rem <= 0) {
        audio.beep(988, 0.35, 0.35); vibrate(180);
        p.idx++; p.beep = null;
        if (p.idx >= times.length) {
          p.running = false; p.left = 0;
          audio.beep(784, 0.25, 0.3, 0.45); audio.beep(1046, 0.45, 0.3, 0.75);
        } else p.endsAt = now + times[p.idx] * 1000;
        store.set('dsp:pick', p);
        render(); wakeCheck();
        return;
      }
    }
    const rem = p.running ? p.endsAt - now : p.left;
    const total = (times[Math.min(p.idx, times.length - 1)] || 1) * 1000;
    const val = document.querySelector('[data-countdown="pick"]');
    if (val) { const s = String(Math.max(0, Math.ceil(rem / 1000))); if (val.textContent !== s) val.textContent = s; }
    const arc = document.querySelector('[data-pick-arc]');
    if (arc) arc.setAttribute('stroke-dashoffset', (326.7 * (1 - clamp(rem / total, 0, 1))).toFixed(1));
    const ring = document.querySelector('[data-pick-ring]');
    if (ring) ring.classList.toggle('low', p.running && rem <= 5000);
  }

  /* ===================== Grafiken ===================== */
  const ICONS = {
    home: '<path d="M3 11l9-7 9 7v9a1 1 0 0 1-1 1h-5v-6h-6v6H4a1 1 0 0 1-1-1z"/>',
    table: '<path d="M4 6h16M4 12h16M4 18h11"/>',
    seats: '<circle cx="12" cy="12" r="4.5"/><circle cx="12" cy="3.5" r="1.6"/><circle cx="12" cy="20.5" r="1.6"/><circle cx="3.5" cy="12" r="1.6"/><circle cx="20.5" cy="12" r="1.6"/>',
    trophy: '<path d="M8 4h8v5a4 4 0 0 1-8 0z"/><path d="M8 6H5a3 3 0 0 0 3.5 4M16 6h3a3 3 0 0 1-3.5 4M12 13v4M8 21h8M9.5 17h5"/>',
    sliders: '<path d="M4 7h9M17 7h3M4 17h3M11 17h9"/><circle cx="15" cy="7" r="2"/><circle cx="9" cy="17" r="2"/>',
    speaker: '<path d="M4 9.5v5h4l5 4v-13l-5 4z"/><path d="M16.5 9a4 4 0 0 1 0 6M19 6.5a7.5 7.5 0 0 1 0 11"/>',
    play: '<path d="M8 5.5l11 6.5-11 6.5z" fill="currentColor"/>',
    pause: '<path d="M8 5h3v14H8zM14 5h3v14h-3z" fill="currentColor"/>',
    plus: '<path d="M12 5v14M5 12h14"/>',
    shuffle: '<path d="M3 7h3.5c2 0 3 1 4 2.5l2.5 5c1 1.5 2 2.5 4 2.5H20M3 17h3.5c1.3 0 2.2-.4 3-1.2M14 8.2c.8-.8 1.7-1.2 3-1.2H20M18 4.5L20.5 7 18 9.5M18 14.5l2.5 2.5-2.5 2.5"/>',
    image: '<rect x="3.5" y="5" width="17" height="14" rx="2"/><path d="M4 16.5l5-5 4 4 2.5-2.5 4.5 4.5"/><circle cx="15.5" cy="9.5" r="1.4"/>',
    copy: '<rect x="9" y="9" width="11" height="11" rx="2"/><path d="M5 15V6a2 2 0 0 1 2-2h8"/>',
    back: '<path d="M14.5 5.5L8 12l6.5 6.5"/>',
    close: '<path d="M6.5 6.5l11 11M17.5 6.5l-11 11"/>',
    download: '<path d="M12 4v11M7 10.5l5 5 5-5M5 20h14"/>',
    check: '<path d="M5 12.5l4.5 4.5L19 7.5"/>',
    share: '<path d="M12 15V3.5M8 7.5l4-4 4 4M6 11v8a1.5 1.5 0 0 0 1.5 1.5h9A1.5 1.5 0 0 0 18 19v-8"/>',
    plus5: '<path d="M12 5v14M5 12h14"/>'
  };
  function icon(n) { return '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' + (ICONS[n] || '') + '</svg>'; }

  const DEFS = '<svg width="0" height="0" style="position:absolute" aria-hidden="true"><defs>' +
    '<linearGradient id="g-gold" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#fff0b8"/><stop offset=".5" stop-color="#e2b955"/><stop offset="1" stop-color="#a87c22"/></linearGradient>' +
    '<linearGradient id="g-pig" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#ffbcd5"/><stop offset="1" stop-color="#f07aa6"/></linearGradient>' +
    '<linearGradient id="g-foil" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#7cc4ff"/><stop offset=".55" stop-color="#b28dff"/><stop offset="1" stop-color="#ff8fb8"/></linearGradient>' +
    '<linearGradient id="g-night" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#15132a"/><stop offset=".62" stop-color="#231b28"/><stop offset="1" stop-color="#2b2017"/></linearGradient>' +
    '<linearGradient id="g-hat" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#4d5fb4"/><stop offset="1" stop-color="#222b63"/></linearGradient>' +
    '<linearGradient id="g-back" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#4a3574"/><stop offset="1" stop-color="#231837"/></linearGradient>' +
    '<radialGradient id="g-felt" cx="50%" cy="38%" r="72%"><stop offset="0" stop-color="#2e6145"/><stop offset="1" stop-color="#163524"/></radialGradient>' +
    '<radialGradient id="g-glow"><stop offset="0" stop-color="#fff3c9" stop-opacity=".5"/><stop offset="1" stop-color="#fff3c9" stop-opacity="0"/></radialGradient>' +
    '<clipPath id="c-body"><ellipse cx="222" cy="176" rx="112" ry="64"/></clipPath>' +
    '</defs></svg>';

  function pigMark() {
    return '<svg viewBox="0 0 40 44" aria-hidden="true"><path d="M20 2l16 5v14c0 10-7 17-16 21C11 38 4 31 4 21V7z" fill="#2a2119" stroke="#d4ad5a" stroke-width="2"/>' +
      '<path d="M12.5 15l-2.5-7 7 3.5z" fill="#e46b98"/><path d="M27.5 15l2.5-7-7 3.5z" fill="#e46b98"/><circle cx="20" cy="22.5" r="10" fill="url(#g-pig)"/>' +
      '<ellipse cx="20" cy="26" rx="5" ry="3.8" fill="#ff9fc2" stroke="#d9628f" stroke-width="1.2"/><ellipse cx="18.3" cy="26" rx="1" ry="1.5" fill="#93365c"/><ellipse cx="21.7" cy="26" rx="1" ry="1.5" fill="#93365c"/>' +
      '<circle cx="16" cy="19.5" r="1.4" fill="#24150e"/><circle cx="24" cy="19.5" r="1.4" fill="#24150e"/></svg>';
  }
  function goldenSau() {
    return '<svg viewBox="0 0 120 104" aria-hidden="true"><path d="M30 86h60l7 15H23z" fill="#5a4330"/><rect x="35" y="79" width="50" height="9" rx="2" fill="#80603f"/>' +
      '<rect x="40" y="60" width="9" height="21" rx="4" fill="#b88a26"/><rect x="73" y="60" width="9" height="21" rx="4" fill="#b88a26"/>' +
      '<path d="M27 47c-8-2-9-12-2-13 5-1 6 6 1 7" fill="none" stroke="#d6a43a" stroke-width="3.5" stroke-linecap="round"/>' +
      '<ellipse cx="58" cy="50" rx="33" ry="21" fill="url(#g-gold)"/><rect x="48" y="62" width="9" height="19" rx="4" fill="url(#g-gold)"/><rect x="81" y="60" width="9" height="21" rx="4" fill="url(#g-gold)"/>' +
      '<circle cx="89" cy="41" r="16.5" fill="url(#g-gold)"/><path d="M83 27l4-13 9 12z" fill="#e3b440"/>' +
      '<ellipse cx="102.5" cy="45" rx="8.5" ry="7" fill="#f8da7c" stroke="#bf8a1f" stroke-width="1.6"/><circle cx="100" cy="45" r="1.5" fill="#7c5510"/><circle cx="105" cy="45" r="1.5" fill="#7c5510"/>' +
      '<circle cx="92" cy="36" r="2.3" fill="#3f2b0b"/><path d="M39 38q15-11 33-6" fill="none" stroke="#fff7da" stroke-width="3" stroke-linecap="round" opacity=".85"/></svg>';
  }
  function star4(x, y, r, fill) {
    const a = r * 0.3, f = v => v.toFixed(1);
    return '<path d="M' + f(x) + ' ' + f(y - r) + 'L' + f(x + a) + ' ' + f(y - a) + 'L' + f(x + r) + ' ' + f(y) + 'L' + f(x + a) + ' ' + f(y + a) + 'L' + f(x) + ' ' + f(y + r) + 'L' + f(x - a) + ' ' + f(y + a) + 'L' + f(x - r) + ' ' + f(y) + 'L' + f(x - a) + ' ' + f(y - a) + 'z" fill="' + fill + '"/>';
  }
  function pigScene() {
    let seed = 1234567;
    const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647;
    let stars = '';
    for (let i = 0; i < 30; i++) stars += '<circle cx="' + (rnd() * 480).toFixed(0) + '" cy="' + (rnd() * 150).toFixed(0) + '" r="' + (0.7 + rnd() * 1.3).toFixed(1) + '" fill="#fff3d6" opacity="' + (0.3 + rnd() * 0.6).toFixed(2) + '"/>';
    const orbs = [[48, 112, '#f3e7c4'], [86, 72, '#5b9be0'], [140, 48, '#a58fb4'], [200, 38, '#e3584c'], [260, 44, '#4fae6f']].map(o =>
      '<circle cx="' + o[0] + '" cy="' + o[1] + '" r="18" fill="' + o[2] + '" opacity=".15"/><circle cx="' + o[0] + '" cy="' + o[1] + '" r="7.5" fill="' + o[2] + '"/><circle cx="' + (o[0] - 2.4) + '" cy="' + (o[1] - 2.4) + '" r="2.3" fill="#fff" opacity=".75"/>').join('');
    let teeth = 'M46 150';
    for (let i = 0; i < 12; i++) teeth += 'l2.6 -6 l2.6 6';
    const card = rot => '<g transform="rotate(' + rot + ' 432 150)"><rect x="416" y="86" width="32" height="46" rx="4" fill="url(#g-back)" stroke="#d4ad5a" stroke-width="2"/><rect x="420" y="90" width="24" height="38" rx="2" fill="none" stroke="#f2d68f" stroke-width=".8" opacity=".55"/><ellipse cx="432" cy="109" rx="6.5" ry="5" fill="#ff9fc2"/><circle cx="430" cy="109" r="1.2" fill="#93365c"/><circle cx="434" cy="109" r="1.2" fill="#93365c"/></g>';
    return '<svg viewBox="0 0 480 300" preserveAspectRatio="xMidYMax slice" role="img" aria-label="Ein rosa Schwein mit Zauberhut steht in einer Schlammpfütze und lässt drei Karten schweben">' +
      '<rect width="480" height="300" fill="url(#g-night)"/>' + stars +
      '<circle cx="446" cy="38" r="36" fill="url(#g-glow)"/><circle cx="446" cy="38" r="14" fill="#f6e7b8"/><circle cx="441" cy="34" r="3" fill="#e6d197"/><circle cx="450" cy="43" r="2" fill="#e6d197"/>' + orbs +
      '<ellipse cx="250" cy="268" rx="226" ry="30" fill="#352214"/><ellipse cx="250" cy="262" rx="204" ry="22" fill="#4a2f1d"/><ellipse cx="196" cy="257" rx="78" ry="6" fill="#62412a" opacity=".8"/>' +
      '<circle cx="62" cy="250" r="5" fill="#4a2f1d"/><circle cx="440" cy="254" r="6" fill="#4a2f1d"/><circle cx="455" cy="240" r="3" fill="#4a2f1d"/><circle cx="76" cy="236" r="3" fill="#4a2f1d"/>' +
      '<rect x="148" y="206" width="26" height="54" rx="11" fill="#d4658f"/><rect x="270" y="206" width="26" height="54" rx="11" fill="#d4658f"/>' +
      '<path d="M112 160c-17-4-22-25-8-30 12-4 15 11 5 14-8 2-12-5-8-9" fill="none" stroke="#ec77a2" stroke-width="7" stroke-linecap="round"/>' +
      '<ellipse cx="222" cy="176" rx="112" ry="64" fill="url(#g-pig)"/>' +
      '<g clip-path="url(#c-body)"><ellipse cx="222" cy="232" rx="124" ry="42" fill="#d9628f" opacity=".5"/><ellipse cx="200" cy="124" rx="86" ry="17" fill="#ffd6e5" opacity=".6"/>' +
      '<path d="M150 158q13-15 28-3 10 11-4 19-17 6-24-6z" fill="#6b4329"/><circle cx="258" cy="200" r="13" fill="#6b4329"/><circle cx="279" cy="190" r="6" fill="#6b4329"/><path d="M196 214q22-9 37 4-4 15-24 13-16-2-13-17z" fill="#5e3a23"/><circle cx="214" cy="150" r="5" fill="#6b4329"/></g>' +
      '<rect x="176" y="210" width="28" height="52" rx="12" fill="#f58cb2"/><rect x="296" y="208" width="28" height="54" rx="12" fill="#f58cb2"/>' +
      '<path d="M176 238h28v12a12 12 0 0 1-12 12h-4a12 12 0 0 1-12-12z" fill="#5e3a23"/><path d="M296 238h28v12a12 12 0 0 1-12 12h-4a12 12 0 0 1-12-12z" fill="#5e3a23"/>' +
      '<path d="M288 124l-26-20 31-3z" fill="#d4658f"/>' +
      '<circle cx="330" cy="146" r="56" fill="url(#g-pig)"/>' +
      '<path d="M372 118l28-15-8 30z" fill="#ec77a2"/>' +
      '<ellipse cx="326" cy="101" rx="55" ry="12.5" fill="#1a2150"/><ellipse cx="326" cy="98" rx="53" ry="10.5" fill="url(#g-hat)"/>' +
      '<path d="M296 98C304 70 318 46 334 30 344 20 356 12 368 6 358 30 352 62 356 98z" fill="url(#g-hat)"/>' +
      '<path d="M297 92C316 99 338 99 355 92L354 82C337 88 316 88 299 82z" fill="#d4ad5a"/>' +
      star4(322, 64, 6, '#f2d68f') + star4(339, 44, 4.5, '#f2d68f') + star4(345, 70, 3.5, '#fff3c9') +
      '<ellipse cx="378" cy="158" rx="26" ry="21" fill="#ff9fc2" stroke="#d9628f" stroke-width="3"/><ellipse cx="370" cy="158" rx="4.5" ry="7" fill="#93365c"/><ellipse cx="387" cy="158" rx="4.5" ry="7" fill="#93365c"/>' +
      '<circle cx="344" cy="129" r="7.5" fill="#24150e"/><circle cx="346.6" cy="126.4" r="2.5" fill="#fff"/>' +
      '<ellipse cx="337" cy="168" rx="13" ry="8" fill="#ff6f9f" opacity=".45"/><path d="M352 186q12 8 24 0" fill="none" stroke="#93365c" stroke-width="3.5" stroke-linecap="round"/>' +
      '<g transform="rotate(-13 76 205)"><rect x="46" y="150" width="62" height="112" rx="4" fill="url(#g-foil)"/><path d="' + teeth + 'z" fill="#a9b7ff"/>' +
      '<path d="M58 160h13l-20 92h-5v-72z" fill="#fff" opacity=".28"/><rect x="46" y="196" width="62" height="17" fill="#1f1610" opacity=".35"/><circle cx="77" cy="234" r="9" fill="#fff" opacity=".35"/></g>' +
      '<ellipse cx="434" cy="112" rx="58" ry="52" fill="url(#g-glow)"/>' + card(-17) + card(0) + card(17) +
      '<path d="M398 150Q412 146 420 134" fill="none" stroke="#f2d68f" stroke-width="2" stroke-dasharray="2 5" stroke-linecap="round" opacity=".85"/>' +
      star4(398, 74, 7, '#f2d68f') + star4(472, 132, 5, '#f2d68f') + star4(462, 168, 6, '#f2d68f') + star4(384, 102, 4, '#fff3c9') +
      '</svg>';
  }
  function bigArrow(dir) {
    const r = 44, cx = 60, cy = 60;
    const a0 = -100 * Math.PI / 180, a1 = 175 * Math.PI / 180;
    const x0 = cx + r * Math.cos(a0), y0 = cy + r * Math.sin(a0), x1 = cx + r * Math.cos(a1), y1 = cy + r * Math.sin(a1);
    const tx = -Math.sin(a1), ty = Math.cos(a1), nx = Math.cos(a1), ny = Math.sin(a1);
    const tip = [x1 + tx * 18, y1 + ty * 18], b1 = [x1 + nx * 14, y1 + ny * 14], b2 = [x1 - nx * 14, y1 - ny * 14];
    const f = v => v.toFixed(1);
    const g = '<path d="M' + f(x0) + ' ' + f(y0) + 'A' + r + ' ' + r + ' 0 1 1 ' + f(x1) + ' ' + f(y1) + '" fill="none" stroke="#e6c06a" stroke-width="12" stroke-linecap="round"/><path d="M' + f(tip[0]) + ' ' + f(tip[1]) + 'L' + f(b1[0]) + ' ' + f(b1[1]) + 'L' + f(b2[0]) + ' ' + f(b2[1]) + 'z" fill="#e6c06a"/>';
    return '<svg viewBox="0 0 120 120" aria-hidden="true"><circle cx="60" cy="60" r="58" fill="url(#g-felt)" stroke="#d4ad5a" stroke-width="2"/>' + (dir === 'left' ? g : '<g transform="matrix(-1 0 0 1 120 0)">' + g + '</g>') + '</svg>';
  }
  function tableSvg(ids, dir, pack, meId) {
    const n = ids.length, cx = 200, cy = 200, R = 160, rt = 116;
    const f = v => v.toFixed(1);
    const parts = ['<svg viewBox="0 0 400 400" role="img" aria-label="Sitzplan mit ' + n + ' Plätzen">'];
    parts.push('<ellipse cx="200" cy="214" rx="' + (rt + 8) + '" ry="' + (rt + 2) + '" fill="#0b0806" opacity=".75"/>' +
      '<circle cx="200" cy="200" r="' + (rt + 6) + '" fill="#4a3320" stroke="#d4ad5a" stroke-width="2.5"/>' +
      '<circle cx="200" cy="200" r="' + rt + '" fill="url(#g-felt)"/>' +
      '<circle cx="200" cy="200" r="' + (rt - 9) + '" fill="none" stroke="#f2d68f" stroke-width="1" stroke-dasharray="2 5" opacity=".4"/>');
    const r = 40, a0 = -100 * Math.PI / 180, a1 = 170 * Math.PI / 180;
    const x0 = cx + r * Math.cos(a0), y0 = cy + r * Math.sin(a0), x1 = cx + r * Math.cos(a1), y1 = cy + r * Math.sin(a1);
    const tx = -Math.sin(a1), ty = Math.cos(a1), nx = Math.cos(a1), ny = Math.sin(a1);
    let arrow = '<path d="M' + f(x0) + ' ' + f(y0) + 'A' + r + ' ' + r + ' 0 1 1 ' + f(x1) + ' ' + f(y1) + '" fill="none" stroke="#f2d68f" stroke-width="6" stroke-linecap="round" opacity=".9"/><path d="M' + f(x1 + tx * 12) + ' ' + f(y1 + ty * 12) + 'L' + f(x1 + nx * 8) + ' ' + f(y1 + ny * 8) + 'L' + f(x1 - nx * 8) + ' ' + f(y1 - ny * 8) + 'z" fill="#f2d68f"/>';
    if (dir !== 'left') arrow = '<g transform="matrix(-1 0 0 1 400 0)">' + arrow + '</g>';
    parts.push(arrow);
    parts.push('<text x="200" y="197" text-anchor="middle" font-family="Cinzel, Georgia, serif" font-size="15" font-weight="700" fill="#f4ebda">Pack ' + (pack || 1) + '</text><text x="200" y="217" text-anchor="middle" font-size="15" font-style="italic" fill="#d8c9b0">nach ' + (dir === 'left' ? 'links' : 'rechts') + '</text>');
    const spacing = 2 * Math.PI * (rt - 24) / Math.max(n, 2);
    const fs = clamp(Math.round(spacing / 4.2), 12, 16);
    const maxCh = clamp(Math.floor(spacing / (fs * 0.55)), 3, 11);
    const firsts = ids.map(id => String(player(id).name).trim().split(/\s+/));
    const short = firsts.map((w, i) => (firsts.some((o, j) => j !== i && o[0].toLowerCase() === w[0].toLowerCase()) && w[1] ? w[0] + ' ' + Array.from(w[1])[0] + '.' : w[0]));
    ids.forEach((id, i) => {
      const p = player(id), me = id === meId, col = safeColor(p.color);
      const a = (-90 + i * 360 / n) * Math.PI / 180;
      const x = cx + R * Math.cos(a), y = cy + R * Math.sin(a);
      const lx = cx + (rt - 24) * Math.cos(a), ly = cy + (rt - 24) * Math.sin(a) + fs / 3;
      parts.push((me ? '<circle cx="' + f(x) + '" cy="' + f(y) + '" r="32" fill="none" stroke="#ff8fb8" stroke-width="4"/>' : '') +
        '<circle cx="' + f(x) + '" cy="' + f(y + 3) + '" r="25" fill="#000" opacity=".35"/>' +
        '<circle cx="' + f(x) + '" cy="' + f(y) + '" r="25" fill="' + col + '" stroke="' + shade(col, 0.4) + '" stroke-width="2.5"/>' +
        '<ellipse cx="' + f(x - 11) + '" cy="' + f(y - 13) + '" rx="6.5" ry="3.8" fill="#fff" opacity=".42" transform="rotate(-35 ' + f(x - 11) + ' ' + f(y - 13) + ')"/>' +
        '<text x="' + f(x) + '" y="' + f(y + 6) + '" text-anchor="middle" font-family="Cinzel, Georgia, serif" font-size="16" font-weight="700" fill="' + inkFor(col) + '">' + esc(label(p.name)) + '</text>' +
        '<text x="' + f(lx) + '" y="' + f(ly) + '" text-anchor="middle" font-size="' + fs + '" font-weight="' + (me ? 700 : 600) + '" fill="' + (me ? '#ff8fb8' : '#f4ebda') + '" paint-order="stroke" stroke="#163524" stroke-width="3">' + esc(trunc(short[i], maxCh)) + '</text>');
    });
    parts.push('</svg>');
    return parts.join('');
  }
  function token(p, size) { const c = safeColor(p.color); return '<span class="token ' + (size || '') + '" style="--c:' + c + ';--t:' + inkFor(c) + '" aria-hidden="true">' + esc(label(p.name)) + '</span>'; }
  function who(id, size) { const p = player(id); return '<span class="who">' + token(p, size) + '<span class="nm">' + esc(p.name) + '</span></span>'; }

  /* ===================== Kopf & Navigation ===================== */
  function header() {
    let mid;
    if (STANDALONE && isHost()) mid = S.current ? '<button class="status ok" data-act="share-link" aria-label="Stand teilen">' + icon('share') + '<span>Teilen</span></button>' : '';
    else { const s = statusInfo(); mid = '<button class="status ' + s.cls + '" id="status" data-act="open-settings" aria-label="Status und Einstellungen"><i></i><span>' + esc(s.txt) + '</span></button>'; }
    return '<header class="top"><button class="brand" data-act="tab" data-tab="live" aria-label="Zum Abend">' + pigMark() + '<span class="brand-name"><small>MTG</small>Drecksauparty</span></button>' + mid +
      '<button class="icon-btn" data-act="open-settings" aria-label="Einstellungen">' + icon('sliders') + '</button></header>';
  }
  function availableTabs() {
    const t = S.current;
    const items = [['live', t ? 'Abend' : 'Start', 'home']];
    if (t && t.rounds.length) items.push(['table', 'Tabelle', 'table']);
    if (t && t.seating) items.push(['seats', 'Sitzplan', 'seats']);
    items.push(['hall', 'Ruhm', 'trophy']);
    return items;
  }
  function nav() {
    const items = availableTabs();
    if (!items.some(i => i[0] === ui.tab)) ui.tab = 'live';
    return '<nav class="tabs" aria-label="Bereiche">' + items.map(i => '<button data-act="tab" data-tab="' + i[0] + '"' + (ui.tab === i[0] ? ' aria-current="page"' : '') + '>' + icon(i[2]) + '<span>' + i[1] + '</span></button>').join('') + '</nav>';
  }

  /* ===================== Rendern ===================== */
  let lastTab = null;
  function render() {
    const app = document.getElementById('app');
    if (!app) return;
    const active = document.activeElement;
    const focusId = active && active.id && active.tagName === 'INPUT' && active.type === 'text' ? active.id : null;
    const y = window.scrollY;
    const html = DEFS + header() + nav() + '<main class="wrap" id="main">' + view() + '</main>' + overlay();
    app.innerHTML = html;
    if (restoreY != null) { window.scrollTo(0, restoreY); restoreY = null; }
    else if (lastTab !== ui.tab) window.scrollTo(0, 0);
    else window.scrollTo(0, y);
    lastTab = ui.tab;
    if (focusId) { const el = document.getElementById(focusId); if (el) { el.focus(); try { const L = el.value.length; el.setSelectionRange(L, L); } catch (e) { /* egal */ } } }
    tick();
    maybeConfetti();
  }
  function view() {
    if (role === 'pending') return bootView();
    if (ui.tab === 'table') return tableView();
    if (ui.tab === 'seats') return seatsView();
    if (ui.tab === 'hall') return hallView();
    return liveView();
  }
  function bootView() {
    return '<section class="hero"><div class="hero-art">' + pigScene() + '</div><h1 class="title"><span class="t-mtg">MTG</span><span class="t-name">Drecksauparty</span></h1><p class="sub">Einen Moment …</p></section>';
  }

  /* ---------- Start ---------- */
  function championsList() {
    const list = [];
    S.history.forEach(h => {
      if (h.demo) return;
      const first = h.ranking.find(r => r.place === 1);
      if (!first) return;
      const p = h.players.find(x => x.id === first.id) || { name: '?' };
      list.push({ year: new Date(h.date).getFullYear(), name: p.name, color: p.color, note: h.name, date: h.date });
    });
    S.pastChampions.forEach((c, i) => list.push({ year: c.year, name: c.name, note: c.note || 'Nachgetragen', date: 0, manual: !c.note, idx: i }));
    return list.sort((a, b) => (b.year - a.year) || ((b.date || 0) - (a.date || 0)));
  }
  function reignHtml() {
    const c = championsList()[0];
    if (!c) return '';
    return '<div class="reign">' + goldenSau() + '<div><span class="muted small">Amtierende Goldene Sau</span><br><b>' + esc(c.name) + '</b> <span class="muted">(' + c.year + ')</span></div></div>';
  }
  function startView() {
    return '<div class="stack-l"><section class="hero"><div class="hero-art">' + pigScene() + '</div>' +
      '<h1 class="title"><span class="t-mtg">MTG</span><span class="t-name">Drecksauparty</span></h1><p class="sub">' + esc(S.subtitle) + ' ' + YEAR + '</p>' + reignHtml() +
      '<div class="actions"><button class="btn primary big" data-act="setup-new">Neues Turnier</button><button class="btn ghost big" data-act="setup-demo">Probelauf</button></div>' +
      '<p class="muted small">Der Probelauf nutzt Beispielnamen und landet nicht in der Ruhmeshalle.</p></section>' +
      '<section class="stack"><h2>So läuft der Abend</h2><ol class="steps">' +
      '<li><b>Spieler & Modus</b><small>Namen eintragen, Turniersystem wählen</small></li>' +
      '<li><b>Sitzplätze</b><small>Die App lost aus, wer neben wem sitzt</small></li>' +
      '<li><b>Draft</b><small>Passrichtung und auf Wunsch Pick-Timer</small></li>' +
      '<li><b>Deckbau</b><small>Countdown und Checkliste</small></li>' +
      '<li><b>Runden</b><small>Faire Paarungen, nie zweimal derselbe Gegner</small></li>' +
      '<li><b>Siegerehrung</b><small>Podest, Awards und die Goldene Sau</small></li></ol></section>' +
      '<p class="fine">Inoffizielle Fan-App für eure Draft-Abende. Magic: The Gathering ist eine Marke von Wizards of the Coast.</p></div>';
  }
  function idleView() {
    return '<section class="hero"><div class="hero-art">' + pigScene() + '</div><h1 class="title"><span class="t-mtg">MTG</span><span class="t-name">Drecksauparty</span></h1>' +
      '<p class="sub">Noch läuft kein Turnier.</p><p class="lead">Sobald es losgeht, siehst du hier deinen Sitzplatz, deinen Gegner, die Timer und die Tabelle.</p>' + reignHtml() +
      '<div class="actions"><button class="btn ghost" data-act="tab" data-tab="hall">Zur Ruhmeshalle</button></div></section>';
  }

  /* ---------- Einrichtung ---------- */
  function defaultConfig(n) {
    return {
      draftType: 'classic', packSize: 14, packs: 3, tables: n >= 11 ? 2 : 1, pickTimer: 'off', buildMinutes: 30,
      system: 'swiss', rounds: E.recommendedSwissRounds(Math.max(2, n)), roundsTouched: false, pairing: 'standings',
      playoff: 'none', thirdPlace: false, bestOf: 3, matchMinutes: 50, minutesTouched: false
    };
  }
  function nextColor(players) {
    const used = new Set(players.map(p => p.color));
    return COLORS.find(c => !used.has(c)) || COLORS[players.length % COLORS.length];
  }
  function newSetup(demo) {
    const players = demo ? SAMPLE.map((n, i) => ({ id: E.uid('p'), name: n, color: COLORS[i], team: null })) : [];
    const su = { step: 0, demo: !!demo, players, cfg: defaultConfig(players.length), teamNames: { A: 'Wildsäue', B: 'Hausschweine' }, name: (demo ? 'Probelauf ' : 'MTG Drecksauparty ') + YEAR, err: '' };
    syncCfg(su);
    return su;
  }
  function ensureTeams(su) {
    const open = su.players.filter(p => p.team !== 'A' && p.team !== 'B');
    if (open.length === su.players.length) { randomTeams(su); return; }
    open.forEach(p => {
      const a = su.players.filter(x => x.team === 'A').length, b = su.players.filter(x => x.team === 'B').length;
      p.team = a <= b ? 'A' : 'B';
    });
  }
  function randomTeams(su) {
    E.shuffle(su.players.map(p => p.id), Math.random).forEach((id, i) => { su.players.find(p => p.id === id).team = i % 2 ? 'B' : 'A'; });
  }
  function syncCfg(su) {
    const c = su.cfg, n = su.players.length;
    if (c.system === 'teams') {
      ensureTeams(su);
      const mx = Math.max(1, E.maxTeamRounds(su.players));
      if (!c.roundsTouched) c.rounds = mx;
      c.rounds = clamp(c.rounds, 1, mx);
    } else {
      const mx = E.maxRounds(Math.max(2, n));
      if (!c.roundsTouched) c.rounds = E.recommendedSwissRounds(Math.max(2, n));
      c.rounds = clamp(c.rounds, 1, mx);
    }
    if (n < 9) c.tables = 1;
    if (c.playoff === 'top4' && n < 4) c.playoff = 'top2';
    if (n < 2) c.playoff = 'none';
  }
  function radios(key, value, options, variant) {
    return '<div class="seg ' + (variant || '') + '" role="radiogroup">' + options.map(o => '<label><input type="radio" name="' + key + '" value="' + o[0] + '" data-cfg="' + key + '"' + (String(o[0]) === String(value) ? ' checked' : '') + '><span><b>' + o[1] + '</b>' + (o[2] ? '<small>' + o[2] + '</small>' : '') + '</span></label>').join('') + '</div>';
  }
  function stepper(key, value, text) {
    return '<div class="stepper"><button type="button" data-act="step" data-key="' + key + '" data-d="-1" aria-label="weniger">−</button><output>' + text + '</output><button type="button" data-act="step" data-key="' + key + '" data-d="1" aria-label="mehr">+</button></div>';
  }
  function setupView() {
    const su = ui.setup;
    const steps = ['Spieler', 'Draft', 'Turnier', 'Start'];
    const track = '<ol class="track" aria-label="Schritte">' + steps.map((s, i) => '<li class="' + (i < su.step ? 'done' : i === su.step ? 'now' : '') + '" title="' + s + '"><span>' + s + '</span></li>').join('') + '</ol>';
    const body = [setupPlayers, setupDraft, setupSystem, setupSummary][su.step](su);
    const v = setupValid(su);
    const last = su.step === 3;
    const actions = '<div class="sticky-actions">' + (su.step === 0 ? '<button class="btn ghost" data-act="setup-cancel">Abbrechen</button>' : '<button class="btn ghost" data-act="setup-back">' + icon('back') + 'Zurück</button>') +
      '<button class="btn primary big" data-act="' + (last ? 'start-tournament' : 'setup-next') + '"' + (v ? ' disabled' : '') + '>' + (last ? 'Turnier starten' : 'Weiter') + '</button></div>';
    return '<div class="stack-l">' + track + body + (v ? '<p class="err">' + esc(v) + '</p>' : '') + actions + '</div>';
  }
  function setupValid(su) {
    const n = su.players.length;
    if (su.step >= 0 && n < 2) return 'Ihr braucht mindestens 2 Spieler.';
    if (su.step >= 2 && su.cfg.system === 'teams') {
      const a = su.players.filter(p => p.team === 'A').length, b = su.players.filter(p => p.team === 'B').length;
      if (!a || !b) return 'Beide Teams brauchen mindestens einen Spieler.';
      if (Math.abs(a - b) > 1) return 'Die Teams dürfen sich höchstens um einen Spieler unterscheiden.';
    }
    return '';
  }
  function setupPlayers(su) {
    const n = su.players.length;
    const known = S.roster.filter(r => !su.players.some(p => p.id === r.id || p.name.toLowerCase() === r.name.toLowerCase()));
    return '<section class="stack"><h1>Wer spielt mit?</h1>' +
      (n < E.MAX_PLAYERS ? '<form class="add-row" data-form="add-player" autocomplete="off"><label class="sr" for="np">Name</label><input type="text" id="np" placeholder="Name eintippen" maxlength="24" enterkeyhint="done" autocapitalize="words"><button class="btn primary" type="submit">' + icon('plus') + 'Dazu</button></form>' : '') +
      (su.err ? '<p class="err">' + esc(su.err) + '</p>' : '') +
      (known.length && n < E.MAX_PLAYERS ? '<div class="stack" style="gap:8px"><span class="muted small">Von früheren Turnieren, antippen zum Hinzufügen</span><div class="chips">' + known.map(r => '<button class="chip" data-act="add-known" data-id="' + esc(r.id) + '">' + token(r, 'sm') + esc(r.name) + '</button>').join('') + '</div></div>' : '') +
      (n ? '<ul class="plist">' + su.players.map((p, i) => '<li><button class="tk" data-act="cycle-color" data-i="' + i + '" aria-label="Farbe von ' + esc(p.name) + ' wechseln">' + token(p) + '</button><span class="nm">' + esc(p.name) + '</span><button class="icon-btn" data-act="remove-player" data-i="' + i + '" aria-label="' + esc(p.name) + ' entfernen">' + icon('close') + '</button></li>').join('') + '</ul>'
        : '<div class="empty"><b>Noch niemand dabei.</b><span>Tippe die Namen nacheinander ein, Enter fügt gleich hinzu. Ein Turnier hat Platz für 2 bis 16 Spieler.</span></div>') +
      '<p class="muted">' + n + ' Spieler' + (n === E.MAX_PLAYERS ? ', mehr passen nicht in ein Turnier' : '') + (n ? '. Tippe auf eine Marke, um die Farbe zu wechseln.' : '') + '</p>' +
      (su.demo ? '<p class="banner">Probelauf mit Beispielnamen. Du kannst sie entfernen oder eigene dazunehmen.</p>' : '') + '</section>';
  }
  function setupDraft(su) {
    const c = su.cfg, n = su.players.length;
    const first = pace => E.pickTimes(c.packSize, c.draftType === 'sealed' ? 'classic' : c.draftType, pace)[0];
    let h = '<section class="stack-l"><h1>Wie wird gedraftet?</h1>' + radios('draftType', c.draftType, [
      ['classic', 'Klassisch', '3 Booster pro Person, pro Pick eine Karte'],
      ['pickTwo', 'Pick-Two', 'Pro Pick zwei Karten, gemacht für 4 Spieler'],
      ['sealed', 'Sealed', 'Jeder baut aus 6 eigenen Boostern, ohne Draft']
    ], 'cards');
    if (n === 4 && c.draftType === 'classic') h += '<p class="banner">Zu viert lohnt sich Pick-Two: Die Packs gehen sonst sehr oft im Kreis.</p>';
    if (c.draftType !== 'sealed') {
      h += '<div class="opt"><div class="lbl">Karten pro Booster</div>' + radios('packSize', c.packSize, [['14', '14 Karten', 'Play Booster, aktueller Standard'], ['15', '15 Karten', 'Ältere Draft-Booster oder Cube']]) + '</div>';
      if (n >= 9) h += '<div class="opt"><div class="lbl">Draft-Tische<small>Bei vielen Spielern könnt ihr an zwei Tischen draften. Gepaart wird trotzdem über alle hinweg.</small></div>' + radios('tables', c.tables, [['1', 'Ein Tisch', n + ' Plätze'], ['2', 'Zwei Tische', Math.ceil(n / 2) + ' und ' + Math.floor(n / 2) + ' Plätze']]) + '</div>';
      h += '<div class="opt"><div class="lbl">Pick-Timer<small>Zählt jeden Pick herunter und piept zum Weitergeben. Läuft auf deinem Gerät.</small></div>' + radios('pickTimer', c.pickTimer, [['off', 'Aus', 'Ihr draftet in eurem Tempo'], ['relaxed', 'Entspannt', first('relaxed') + ' Sekunden für den ersten Pick, dann weniger'], ['fast', 'Zügig', first('fast') + ' Sekunden für den ersten Pick, dann weniger']]) + '</div>';
    }
    h += '<div class="opt"><div class="lbl">Zeit für den Deckbau</div>' + stepper('buildMinutes', c.buildMinutes, c.buildMinutes + ' Min.') + '</div></section>';
    return h;
  }
  function setupSystem(su) {
    const c = su.cfg, n = su.players.length;
    const odd = n % 2 === 1;
    const sysOpts = [
      ['swiss', 'Schweizer System', 'Empfohlen. ' + E.recommendedSwissRounds(n) + ' Runden, niemand fliegt raus, Gleichstarke treffen sich'],
      ['roundRobin', 'Jeder gegen jeden', E.maxRounds(n) + ' Runden, alle spielen gegen alle'],
      ['knockout', 'K.-o.-System', E.koRoundCount(n) + ' Runden, wer verliert, scheidet aus'],
      ['teams', 'Team-Duell', 'Zwei Teams, jeder spielt gegen das andere Team']
    ];
    let h = '<section class="stack-l"><h1>Welches Turnier?</h1>' + radios('system', c.system, sysOpts, 'cards');
    if (c.system === 'teams') h += teamEditor(su);
    if (c.system === 'swiss' || c.system === 'teams') {
      const mx = c.system === 'teams' ? E.maxTeamRounds(su.players) : E.maxRounds(n);
      const rec = c.system === 'teams' ? mx : E.recommendedSwissRounds(n);
      h += '<div class="opt"><div class="lbl">Runden<small>Empfohlen: ' + rec + '. Höchstens ' + mx + ', sonst müsste jemand zweimal gegen denselben Gegner.</small></div>' + stepper('rounds', c.rounds, c.rounds + ' ' + plural(c.rounds, 'Runde', 'Runden')) + '</div>';
      h += '<div class="opt"><div class="lbl">Paarung<small>So oder so: Niemand spielt im Turnier zweimal gegen denselben Gegner.</small></div>' + radios('pairing', c.pairing, [['standings', 'Nach Punktestand', 'Gleich starke Spieler treffen sich. Runde 1 wird ausgelost'], ['random', 'Zufall', 'Jede Runde wird neu ausgelost']]) + '</div>';
    }
    if (c.system === 'swiss' || c.system === 'roundRobin') {
      const po = [['none', 'Kein Finale', 'Die Tabelle entscheidet'], ['top2', 'Finale der Top 2', 'Die zwei Besten spielen um den Sieg']];
      if (n >= 4) po.push(['top4', 'Top 4', 'Halbfinale und Finale']);
      h += '<div class="opt"><div class="lbl">Finale<small>Im Finale ist ein Rematch erlaubt, in den Vorrunden nie.</small></div>' + radios('playoff', c.playoff, po) + '</div>';
    }
    if (c.system === 'knockout' || ((c.system === 'swiss' || c.system === 'roundRobin') && c.playoff === 'top4')) {
      h += '<div class="opt"><div class="lbl">Spiel um Platz 3</div>' + radios('thirdPlace', String(c.thirdPlace), [['false', 'Nein', 'Die Halbfinal-Verlierer teilen sich Platz 3'], ['true', 'Ja', 'Die Halbfinal-Verlierer spielen um Platz 3']]) + '</div>';
    }
    h += '<div class="opt"><div class="lbl">Match-Format</div>' + radios('bestOf', c.bestOf, [['3', 'Best-of-3', 'Wer zuerst 2 Spiele gewinnt'], ['1', 'Best-of-1', 'Ein Spiel pro Match']]) + '</div>';
    h += '<div class="opt"><div class="lbl">Zeit pro Runde</div>' + stepper('matchMinutes', c.matchMinutes, c.matchMinutes + ' Min.') + '</div>';
    if ((odd && c.system !== 'knockout' && c.system !== 'teams') || (c.system === 'teams' && odd)) h += '<p class="banner">Bei ' + n + ' Spielern hat pro Runde einer spielfrei. Wie offiziell bekommt das Freilos der Tabellenletzte, der noch keins hatte. Es zählt als ' + (c.bestOf === 1 ? '1:0' : '2:0') + '-Sieg.</p>';
    if (c.system === 'knockout' && (n & (n - 1))) { let P = 1; while (P < n) P *= 2; h += '<p class="banner">' + (P - n) + ' ' + plural(P - n, 'Spieler kommt', 'Spieler kommen') + ' per Freilos direkt in Runde 2. Wer, wird ausgelost.</p>'; }
    return h + '</section>';
  }
  function teamEditor(su) {
    const col = k => {
      const list = su.players.filter(p => p.team === k);
      return '<div class="team-col"><label class="sr" for="team-' + k + '">Teamname</label><input type="text" id="team-' + k + '" value="' + esc(su.teamNames[k]) + '" maxlength="20" data-team-name="' + k + '">' +
        '<ul class="plist">' + list.map(p => '<li><button class="tk" data-act="team-toggle" data-id="' + esc(p.id) + '" aria-label="' + esc(p.name) + ' ins andere Team">' + token(p) + '</button><span class="nm">' + esc(p.name) + '</span></li>').join('') + '</ul></div>';
    };
    const a = su.players.filter(p => p.team === 'A').length, b = su.players.filter(p => p.team === 'B').length;
    return '<div class="opt"><div class="lbl">Teams<small>Tippe auf eine Marke, um den Spieler ins andere Team zu schicken. Die Namen kannst du ändern.</small></div><div class="team-cols">' + col('A') + col('B') + '</div>' +
      '<div class="actions"><button class="btn ghost small" data-act="teams-random">' + icon('shuffle') + 'Zufällig verteilen</button><span class="muted small">' + a + ' gegen ' + b + '</span></div></div>';
  }
  function cfgSummary(c, n, teams) {
    const rows = [];
    rows.push(['Draft', c.draftType === 'sealed' ? 'Sealed, 6 Booster pro Person' : DRAFT_NAME[c.draftType] + ', 3 Booster mit ' + c.packSize + ' Karten' + (c.tables === 2 ? ', zwei Tische' : '') + (c.pickTimer !== 'off' ? ', Pick-Timer ' + (c.pickTimer === 'fast' ? 'zügig' : 'entspannt') : '')]);
    let sys = SYSTEM_NAME[c.system];
    if (c.system === 'swiss') sys += ', ' + c.rounds + ' ' + plural(c.rounds, 'Runde', 'Runden') + ', ' + (c.pairing === 'random' ? 'Zufall' : 'nach Punktestand');
    if (c.system === 'roundRobin') sys += ', ' + E.maxRounds(n) + ' Runden';
    if (c.system === 'knockout') sys += ', ' + E.koRoundCount(n) + ' Runden' + (c.thirdPlace ? ', mit Spiel um Platz 3' : '');
    if (c.system === 'teams') sys += ' ' + esc(teams.A) + ' gegen ' + esc(teams.B) + ', ' + c.rounds + ' ' + plural(c.rounds, 'Runde', 'Runden');
    if ((c.system === 'swiss' || c.system === 'roundRobin') && c.playoff !== 'none') sys += ', danach ' + (c.playoff === 'top4' ? 'Top 4' : 'Finale der Top 2');
    rows.push(['Turnier', sys]);
    rows.push(['Matches', (c.bestOf === 1 ? 'Best-of-1' : 'Best-of-3') + ', ' + c.matchMinutes + ' Min. pro Runde, Deckbau ' + c.buildMinutes + ' Min.']);
    rows.push(['Dauer', 'ca. ' + duration(E.estimateMinutes(c, n))]);
    return rows;
  }
  function setupSummary(su) {
    const n = su.players.length;
    const rows = [['Spieler', n + ': ' + su.players.map(p => esc(p.name)).join(', ')]].concat(cfgSummary(su.cfg, n, su.teamNames));
    return '<section class="stack-l"><h1>Alles bereit?</h1>' +
      '<label class="field"><span>Name des Turniers</span><input type="text" id="tname" value="' + esc(su.name) + '" maxlength="40"></label>' +
      '<div class="panel"><dl class="kv">' + rows.map(r => '<dt>' + r[0] + '</dt><dd>' + r[1] + '</dd>').join('') + '</dl></div>' +
      '<p class="muted">Nach dem Start lost die App ' + (su.cfg.draftType === 'sealed' ? 'die erste Runde nach dem Deckbau aus.' : 'zuerst die Sitzplätze aus.') + '</p></section>';
  }

  /* ---------- Abend ---------- */
  function trackHtml(t) {
    const stages = t.config.draftType === 'sealed'
      ? [['build', 'Deckbau'], ['rounds', 'Runden'], ['ceremony', 'Siegerehrung']]
      : [['seating', 'Sitzplätze'], ['draft', 'Draft'], ['build', 'Deckbau'], ['rounds', 'Runden'], ['ceremony', 'Siegerehrung']];
    const idx = stages.findIndex(s => s[0] === t.phase);
    return '<ol class="track" aria-label="Ablauf des Abends">' + stages.map((s, i) => '<li class="' + (i < idx ? 'done' : i === idx ? 'now' : '') + '"' + (i === idx ? ' aria-current="step"' : '') + ' title="' + s[1] + '"><span>' + s[1] + '</span></li>').join('') + '</ol>';
  }
  function liveView() {
    const t = S.current;
    if (isHost() && ui.setup) return setupView();
    if (!t) return isHost() ? startView() : idleView();
    const parts = [trackHtml(t)];
    if (isHost() && (pf.status === 'error' || pf.status === 'blocked')) parts.push('<p class="banner warn">' + esc(pf.error) + (pf.status === 'error' ? ' <button class="btn quiet small" data-act="share-now">Nochmal versuchen</button>' : '') + '</p>');
    if (isHost() && pf.unshared && canShare()) parts.push('<p class="banner pink">Auf diesem Gerät gibt es Änderungen, die deine Freunde noch nicht sehen. <button class="btn quiet small" data-act="share-now">Jetzt teilen</button></p>');
    if (pf.link) parts.push('<p class="banner">Geteilter Stand von ' + clock(S.updatedAt) + ' Uhr. Neue Ergebnisse kommen mit dem nächsten Link aus eurer Gruppe.</p>');
    if (t.demo) parts.push('<p class="banner">Probelauf mit Beispielnamen. Er landet nicht in der Ruhmeshalle.</p>');
    if (!isHost()) parts.push(meCard(t));
    if (t.phase === 'seating') parts.push(seatingPhase(t));
    else if (t.phase === 'draft') parts.push(draftPhase(t));
    else if (t.phase === 'build') parts.push(buildPhase(t));
    else if (t.phase === 'rounds') parts.push(roundPhase(t));
    else if (t.phase === 'ceremony') parts.push(ceremonyPhase(t));
    return '<div class="stack-l">' + parts.join('') + '</div>';
  }
  function seatInfo(t, id) {
    if (!t.seating) return null;
    for (let ti = 0; ti < t.seating.length; ti++) {
      const ids = t.seating[ti], si = ids.indexOf(id);
      if (si < 0) continue;
      const n = ids.length;
      return { table: ti, multi: t.seating.length > 1, left: ids[(si + 1) % n], right: ids[(si - 1 + n) % n], n };
    }
    return null;
  }
  function meCard(t) {
    const me = prefs.me && t.players.find(p => p.id === prefs.me);
    const sel = '<label class="sr" for="me-select">Wer bist du?</label><select id="me-select" data-me><option value="">' + (me ? 'Jemand anderes …' : 'Wer bist du?') + '</option>' + t.players.map(p => '<option value="' + esc(p.id) + '"' + (me && p.id === me.id ? ' selected' : '') + '>' + esc(p.name) + '</option>').join('') + '</select>';
    if (!me) return '<div class="me-card"><div class="big">Tippe deinen Namen an</div><p class="muted">Dann zeigt dir die App deinen Platz und deinen Gegner.</p>' + sel + '</div>';
    let big = '', sub = '';
    const nm = id => esc(player(id).name);
    if (t.phase === 'seating' || t.phase === 'draft') {
      const s = seatInfo(t, me.id);
      if (s) {
        const where = s.multi ? 'Tisch ' + (s.table + 1) + ': ' : '';
        if (t.phase === 'seating') {
          big = s.n === 2 ? where + 'Du sitzt ' + nm(s.left) + ' gegenüber.' : where + 'Links von dir sitzt ' + nm(s.left) + ', rechts ' + nm(s.right) + '.';
          sub = 'Pack 1 gibst du nach links an ' + nm(s.left) + ' weiter.';
        } else {
          const pk = t.draft.pack, dir = E.passDirection(pk);
          big = 'Pack ' + pk + ': Gib an ' + nm(dir === 'left' ? s.left : s.right) + ' weiter.';
          sub = 'Du bekommst die Karten von ' + nm(dir === 'left' ? s.right : s.left) + '.';
        }
      }
    } else if (t.phase === 'build') {
      big = 'Deckbau: <span data-countdown="build">' + countdown(timerRemaining(t.build)) + '</span>';
      sub = 'Mindestens 40 Karten, etwa 17 davon Länder.';
    } else if (t.phase === 'rounds') {
      const r = t.rounds[t.rounds.length - 1];
      const m = r.matches.find(x => x.a === me.id || x.b === me.id);
      if (!m) { big = 'Diese Runde bist du nicht dabei.'; sub = 'Zeit für Snacks und gute Ratschläge.'; }
      else if (m.b === BYE) { big = m.walkover ? 'Du gewinnst kampflos.' : 'Du hast spielfrei.'; sub = m.walkover ? 'Dein Gegner ist ausgestiegen.' : 'Freilos, zählt als ' + (t.config.bestOf === 1 ? '1:0' : '2:0') + '-Sieg.'; }
      else {
        const opp = m.a === me.id ? m.b : m.a;
        big = (m.third ? 'Spiel um Platz 3' : 'Tisch ' + m.table) + ': gegen ' + nm(opp);
        if (m.res) { const mine = m.a === me.id ? [m.res.ga, m.res.gb] : [m.res.gb, m.res.ga]; sub = 'Ergebnis: ' + mine[0] + ':' + mine[1] + (mine[0] > mine[1] ? ', stark gespielt!' : mine[0] < mine[1] ? ', nächste Runde wird besser.' : ', unentschieden.'); }
        else sub = 'Viel Glück! Restzeit: <span data-countdown="round">' + countdown(timerRemaining(r.timer)) + '</span>';
      }
    } else if (t.phase === 'ceremony') {
      const rk = E.finalRanking(t);
      const mine = rk.find(x => x.id === me.id);
      big = mine ? (mine.place === 1 ? 'Du hast die Goldene Sau geholt!' : 'Du bist Platz ' + mine.place + '.') : '';
      sub = mine && mine.place <= 3 ? 'Ab aufs Podest.' : 'Danke fürs Mitspielen.';
    }
    return '<div class="me-card"><div class="big">' + big + '</div>' + (sub ? '<p>' + sub + '</p>' : '') + sel + '</div>';
  }
  function tablesHtml(t, dir, pack) {
    const meId = prefs.me;
    return '<div class="tables">' + t.seating.map((ids, ti) => {
      const n = ids.length;
      const list = ids.map((id, si) => {
        const left = ids[(si + 1) % n], right = ids[(si - 1 + n) % n];
        return '<li class="' + (id === meId ? 'me' : '') + '">' + token(player(id), 'sm') + '<span class="two"><b>' + esc(player(id).name) + '</b><small>' + (n === 2 ? 'gegenüber ' + esc(player(left).name) : 'Links: ' + esc(player(left).name) + '. Rechts: ' + esc(player(right).name) + '.') + '</small></span></li>';
      }).join('');
      return '<figure class="table-fig" style="margin:0">' + (t.seating.length > 1 ? '<h3>Tisch ' + (ti + 1) + '</h3>' : '') + tableSvg(ids, dir, pack, meId) + '<ul class="seat-list">' + list + '</ul></figure>';
    }).join('') + '</div>';
  }
  function seatingPhase(t) {
    const host = isHost();
    return '<section class="stack"><div class="section-head"><h1>Sitzplätze</h1>' + (host ? '<button class="btn ghost small" data-act="reseat">' + icon('shuffle') + 'Neu auslosen</button>' : '') + '</div>' +
      '<p class="lead">Setzt euch so hin wie auf dem Plan. Pack 1 und 3 gebt ihr nach links weiter, Pack 2 nach rechts.</p>' +
      tablesHtml(t, 'left', 1) +
      (host && STANDALONE ? '<div class="actions"><button class="btn ghost" data-act="share-link">' + icon('share') + 'Sitzplan teilen</button></div>' : '') +
      (host ? '<div class="sticky-actions"><button class="btn primary big" data-act="start-draft">Draft starten</button></div>' : '') + '</section>';
  }
  function draftPhase(t) {
    const pk = t.draft.pack, dir = E.passDirection(pk), host = isHost();
    const word = dir === 'left' ? 'links' : 'rechts';
    const per = t.config.draftType === 'pickTwo' ? 'zwei Karten' : 'eine Karte';
    let h = '<section class="stack"><h1>Pack ' + pk + ' von ' + t.config.packs + '</h1>' +
      '<div class="direction">' + bigArrow(dir) + '<div><div class="dir-word">nach ' + word + '</div><p>Öffnet euren ' + ordinal(pk) + ' Booster, nehmt ' + per + ' und gebt den Rest nach ' + word + ' weiter' + (dir === 'left' ? ', also im Uhrzeigersinn.' : ', also gegen den Uhrzeigersinn.') + '</p></div></div>';
    if (host && t.config.pickTimer !== 'off') h += pickTimerHtml(t);
    h += tablesHtml(t, dir, pk);
    if (host) h += '<div class="sticky-actions">' + (pk > 1 ? '<button class="btn ghost" data-act="prev-pack">' + icon('back') + 'Zurück</button>' : '<button class="btn ghost" data-act="back-seating">' + icon('back') + 'Sitzplan</button>') +
      '<button class="btn primary big" data-act="next-pack">' + (pk < t.config.packs ? 'Pack ' + (pk + 1) + ' starten' : 'Draft beenden') + '</button></div>';
    return h + '</section>';
  }
  function pickTimerHtml(t) {
    const st = pickState(t), p = st.p, times = st.times;
    const per = t.config.draftType === 'pickTwo' ? 2 : 1;
    if (p.idx >= times.length) {
      return '<div class="panel picktimer"><h2>Pack ist durch</h2><p class="muted">' + (per === 2 ? 'Die letzten zwei Karten' : 'Die letzte Karte') + ' gebt ihr einfach weiter. Dann geht es mit dem nächsten Pack weiter.</p><button class="btn quiet" data-act="pick-reset">Pick-Timer neu starten</button></div>';
    }
    const rem = p.running ? p.endsAt - Date.now() : p.left;
    const cards = t.config.packSize - p.idx * per;
    return '<div class="panel picktimer"><div class="ring" data-pick-ring><svg viewBox="0 0 120 120" aria-hidden="true"><circle cx="60" cy="60" r="52" fill="none" stroke="#3b3025" stroke-width="10"/><circle data-pick-arc cx="60" cy="60" r="52" fill="none" stroke="#e6c06a" stroke-width="10" stroke-linecap="round" stroke-dasharray="326.7" stroke-dashoffset="0"/></svg><div class="val" data-countdown="pick">' + Math.max(0, Math.ceil(rem / 1000)) + '</div></div>' +
      '<p><b>Pick ' + (p.idx + 1) + ' von ' + times.length + '</b><br><span class="muted">Noch ' + cards + ' Karten im Pack</span></p>' +
      '<div class="actions" style="justify-content:center"><button class="btn ' + (p.running ? 'ghost' : 'primary') + '" data-act="pick-toggle">' + (p.running ? icon('pause') + 'Pause' : icon('play') + (p.started ? 'Weiter' : 'Timer starten')) + '</button><button class="btn ghost" data-act="pick-next">Nächster Pick</button></div>' +
      '<button class="btn quiet small" data-act="pick-reset">Pack von vorn</button></div>';
  }
  function timerButtons(key, tm) {
    if (!tm.endsAt && !tm.started) return '<button class="btn primary" data-act="timer" data-key="' + key + '" data-op="start">' + icon('play') + 'Zeit starten</button>';
    let h = tm.endsAt ? '<button class="btn ghost" data-act="timer" data-key="' + key + '" data-op="pause">' + icon('pause') + 'Pause</button>' : '<button class="btn primary" data-act="timer" data-key="' + key + '" data-op="start">' + icon('play') + 'Weiter</button>';
    h += '<button class="btn ghost" data-act="timer" data-key="' + key + '" data-op="add">+5 Min.</button>';
    if (!tm.endsAt) h += '<button class="btn quiet" data-act="timer" data-key="' + key + '" data-op="reset">Zurücksetzen</button>';
    return h;
  }
  function buildPhase(t) {
    const b = t.build, host = isHost();
    const rem = timerRemaining(b);
    return '<section class="stack"><h1>Deckbau</h1>' +
      (t.config.draftType === 'sealed' ? '<p class="lead">Jeder öffnet seine 6 Booster und baut daraus ein Deck.</p>' : '') +
      '<div class="timer-card"><div class="lbl"><span>Zeit für den Deckbau</span><span>' + Math.round((b.total || b.minutes * 60000) / 60000) + ' Min.</span></div><div class="bigtimer' + (b.endsAt ? '' : ' idle') + '" data-countdown="build">' + countdown(rem) + '</div><div class="timer-bar"><i data-bar="build"></i></div>' +
      (host ? '<div class="actions">' + timerButtons('build', b) + '</div>' : '') + '</div>' +
      (b.endsAt && rem <= 0 ? '<p class="timeup"><b>Zeit ist um.</b> Letzte Karten einsortieren, dann wird ausgelost.</p>' : '') +
      '<div class="panel stack"><h2>Checkliste</h2><ul class="seat-list" style="padding:0">' +
      ['Mindestens 40 Karten im Deck', 'Etwa 17 Länder, bei vielen billigen Sprüchen 16', 'Standardländer liegen für alle in der Mitte', 'Alle übrigen Karten sind euer Sideboard', 'Gut mischen und das Deck einmal zum Abheben reichen'].map(x => '<li>' + icon('check').replace('<svg', '<svg width="20" height="20" style="color:var(--gold);flex:none"') + x + '</li>').join('') + '</ul></div>' +
      (host ? '<div class="sticky-actions">' + (t.config.draftType !== 'sealed' ? '<button class="btn ghost" data-act="back-draft">' + icon('back') + 'Draft</button>' : '') + '<button class="btn primary big" data-act="pair-next">' + (t.config.system === 'knockout' ? 'Erste K.-o.-Runde auslosen' : 'Runde 1 auslosen') + '</button></div>' : '') + '</section>';
  }

  /* ---------- Runden ---------- */
  function roundTitle(t, r) {
    if (r.kind === 'main') {
      const total = E.mainRoundTotal(t);
      return { main: 'Runde ' + r.no, sub: 'von ' + total + (t.config.system === 'teams' ? ' im Team-Duell' : '') };
    }
    if (r.kind === 'playoff') return { main: r.stage, sub: 'Finalrunde' };
    const ko = E.roundsOfKind(t, 'ko');
    const idx = ko.indexOf(r) + 1;
    return { main: r.stage === 'Runde' ? 'Runde ' + idx : r.stage, sub: 'K.-o.-Runde ' + idx + ' von ' + E.koRoundCount(t.players.length) };
  }
  function nextLabel(t) {
    const cfg = t.config;
    const last = t.rounds[t.rounds.length - 1];
    if (cfg.system === 'knockout') {
      const br = last.matches.filter(m => !m.third).length;
      return br > 1 ? E.koStageName(br / 2) + ' auslosen' : 'Zur Siegerehrung';
    }
    const main = E.roundsOfKind(t, 'main').length, total = E.mainRoundTotal(t);
    if (last.kind === 'main' && main < total) return 'Runde ' + (main + 1) + ' auslosen';
    if ((cfg.system === 'swiss' || cfg.system === 'roundRobin') && cfg.playoff !== 'none') {
      const active = t.players.filter(p => !p.dropped).length;
      const cut = cfg.playoff === 'top4' && active >= 4 ? 4 : 2;
      const po = E.roundsOfKind(t, 'playoff');
      if (!po.length && active >= 2) return cut === 4 ? 'Halbfinale auslosen' : 'Finale auslosen';
      if (po.length === 1 && po[0].cut === 4) return 'Finale auslosen';
    }
    return 'Zur Siegerehrung';
  }
  function recordMap(t, upto) {
    const kinds = t.config.system === 'knockout' ? ['ko'] : ['main'];
    const st = E.computeStandings(t.players, t.rounds.slice(0, upto), { bestOf: t.config.bestOf, kinds });
    return new Map(st.map(s => [s.id, s]));
  }
  const recTxt = s => (s ? s.w + '–' + s.l + (s.d ? '–' + s.d : '') : '');
  function matchCard(t, r, m, rec, editable) {
    const A = player(m.a), host = isHost() && editable;
    const mine = prefs.me && (m.a === prefs.me || m.b === prefs.me);
    if (m.b === BYE) {
      return '<div class="bye' + (mine ? ' mine' : '') + '">' + token(A) + '<div><b>' + esc(A.name) + '</b> ' + (m.walkover ? 'gewinnt kampflos' : 'hat spielfrei') + '<br><span class="muted small">' + (m.walkover ? 'Der Gegner ist ausgestiegen.' : 'Freilos, zählt als ' + (t.config.bestOf === 1 ? '1:0' : '2:0') + '-Sieg.') + '</span></div></div>';
    }
    const B = player(m.b), w = E.winnerOf(m);
    const team = id => (t.config.system === 'teams' ? '<i class="tdot" style="background:' + (player(id).team === 'A' ? 'var(--pink)' : '#6fb7ff') + '" title="' + esc(t.teams[player(id).team].name) + '"></i>' : '');
    const side = (p, id, right) => '<div class="side' + (right ? ' right' : '') + (w === id ? ' win' : w ? ' lose' : '') + '">' + token(p) + '<span class="nm">' + esc(p.name) + '<span class="rec">' + team(id) + recTxt(rec.get(id)) + '</span></span></div>';
    return '<article class="match' + (mine ? ' mine' : '') + '"><div class="mh"><b>' + (m.third ? 'Spiel um Platz 3' : 'Tisch ' + m.table) + '</b>' + (m.res && m.res.walkover ? '<span>kampflos</span>' : '') + '</div>' +
      '<div class="vs">' + side(A, m.a, false) + '<div class="score' + (m.res ? '' : ' open') + '">' + (m.res ? m.res.ga + ':' + m.res.gb : 'gegen') + '</div>' + side(B, m.b, true) + '</div>' +
      (host ? '<div class="act"><button class="btn ' + (m.res ? 'ghost' : 'primary') + ' small" data-act="enter-result" data-m="' + esc(m.id) + '">' + (m.res ? 'Ändern' : 'Ergebnis eintragen') + '</button></div>' : '') + '</article>';
  }
  function timerCard(r) {
    const tm = r.timer, rem = timerRemaining(tm);
    return '<div class="timer-card"><div class="lbl"><span>Rundenzeit</span><span>' + Math.round((tm.total || tm.minutes * 60000) / 60000) + ' Min.</span></div><div class="bigtimer' + (tm.endsAt ? '' : ' idle') + '" data-countdown="round">' + countdown(rem) + '</div><div class="timer-bar"><i data-bar="round"></i></div>' +
      (isHost() ? '<div class="actions">' + timerButtons('round', tm) + '</div>' : '') + '</div>' +
      (tm.endsAt && rem <= 0 ? '<p class="timeup"><b>Zeit!</b> Der aktive Spieler beendet seinen Zug, danach folgen noch fünf Züge. Hat dann niemand gewonnen, ist das Spiel unentschieden.</p>' : '');
  }
  function roundPhase(t) {
    const r = t.rounds[t.rounds.length - 1];
    const host = isHost();
    const title = roundTitle(t, r);
    const rec = recordMap(t, t.rounds.length - 1);
    const open = r.matches.filter(m => !m.res).length;
    const entered = r.matches.filter(m => m.res && m.b !== BYE && !m.res.walkover).length;
    const sys = t.config.system;
    const canRepair = !entered && ((r.kind === 'main' && (sys === 'swiss' || sys === 'teams')) || (r.kind === 'ko' && E.roundsOfKind(t, 'ko').length === 1));
    let h = '<div class="cols"><section class="stack">' +
      '<div class="section-head"><h1>' + esc(title.main) + '</h1><span class="muted">' + esc(title.sub) + '</span></div>' +
      ((r.warnings || []).indexOf('rematch') >= 0 ? '<p class="banner warn">Nach den Ausstiegen ging es nicht ohne ein Rematch. Die App hat die beste mögliche Paarung gewählt.</p>' : '') +
      timerCard(r) +
      '<div class="pairings">' + r.matches.map(m => matchCard(t, r, m, rec, true)).join('') + '</div>';
    if (host) {
      h += '<div class="actions">' + (STANDALONE ? '<button class="btn ghost small" data-act="share-link">' + icon('share') + 'Paarungen teilen</button>' : '') + '<button class="btn ghost small" data-act="announce">' + icon('speaker') + 'Paarungen vorlesen</button>' +
        (canRepair ? '<button class="btn ghost small" data-act="repair">' + icon('shuffle') + 'Neu auslosen</button>' : '') +
        (t.demo && open ? '<button class="btn ghost small" data-act="random-results">Ergebnisse auswürfeln</button>' : '') + '</div>' +
        '<div class="sticky-actions">' + (open ? '<button class="btn primary big" disabled>Noch ' + open + ' ' + plural(open, 'Ergebnis', 'Ergebnisse') + ' offen</button>' : '<button class="btn primary big" data-act="close-round">' + nextLabel(t) + '</button>') + '</div>';
    } else {
      h += '<div class="actions"><button class="btn ghost small" data-act="announce">' + icon('speaker') + 'Vorlesen</button></div>' +
        '<p class="muted">' + (open ? 'Noch ' + open + ' ' + plural(open, 'Ergebnis', 'Ergebnisse') + ' offen.' : 'Alle Ergebnisse sind da. Gleich geht es weiter.') + '</p>';
    }
    h += pastRounds(t) + '</section><aside class="side stack">' + miniTable(t) + '</aside></div>';
    return h;
  }
  function pastRounds(t) {
    if (t.rounds.length < 2) return '';
    const editableKinds = t.config.system === 'knockout' ? [] : ['main'];
    return '<details class="past"><summary><span>Frühere Runden</span><span class="muted">' + (t.rounds.length - 1) + '</span></summary><div>' +
      t.rounds.slice(0, -1).map((r, i) => {
        const rec = recordMap(t, i);
        return '<h3>' + esc(roundTitle(t, r).main) + '</h3><div class="pairings">' + r.matches.map(m => matchCard(t, r, m, rec, editableKinds.indexOf(r.kind) >= 0)).join('') + '</div>';
      }).join('') +
      (t.config.system !== 'knockout' && isHost() ? '<p class="muted small">Geänderte Ergebnisse fließen in die Tabelle ein. Bereits ausgeloste Runden bleiben, wie sie sind.</p>' : '') + '</div></details>';
  }
  function miniTable(t) {
    if (t.config.system === 'knockout') {
      const alive = t.players.filter(p => !koOut(t, p.id));
      return '<div class="panel stack"><h2>Noch im Turnier</h2><div class="chips">' + alive.map(p => '<span class="who">' + token(p, 'sm') + '<span class="nm">' + esc(p.name) + '</span></span>').join('') + '</div><button class="btn ghost small" data-act="tab" data-tab="table">Turnierbaum ansehen</button></div>';
    }
    const st = E.standingsFor(t);
    let h = '<div class="panel stack"><div class="section-head"><h2>Tabelle</h2><button class="btn quiet small" data-act="tab" data-tab="table">Alles ansehen</button></div>';
    if (t.config.system === 'teams') h += teamScoreHtml(t);
    h += '<table><thead><tr><th>Platz</th><th>Spieler</th><th class="num">Pkt.</th><th class="num">Bilanz</th></tr></thead><tbody>' +
      st.map(s => '<tr class="' + (s.id === prefs.me ? 'me' : '') + (s.dropped ? ' dropped' : '') + '"><td class="place">' + s.rank + '</td><td>' + who(s.id, 'sm') + '</td><td class="num">' + s.mp + '</td><td class="num">' + recTxt(s) + '</td></tr>').join('') + '</tbody></table></div>';
    return h;
  }
  function koOut(t, id) {
    return E.roundsOfKind(t, 'ko').some(r => r.matches.some(m => !m.third && E.loserOf(m) === id)) || t.players.find(p => p.id === id).dropped;
  }
  function teamScoreHtml(t) {
    const s = E.teamScore(t);
    const f = v => String(v).replace('.', ',');
    return '<div class="teamscore"><div><div class="pts" style="color:var(--pink)">' + f(s.A) + '</div><div class="nm">' + esc(t.teams.A.name) + '</div></div><div class="muted">:</div><div><div class="pts" style="color:#6fb7ff">' + f(s.B) + '</div><div class="nm">' + esc(t.teams.B.name) + '</div></div></div>';
  }

  /* ---------- Tabelle ---------- */
  function tableView() {
    const t = S.current;
    if (!t) return liveView();
    if (t.config.system === 'knockout') return '<section class="stack"><h1>Turnierbaum</h1><p class="lead">Wer verliert, scheidet aus. Freilose wurden ausgelost.</p>' + bracketHtml(E.roundsOfKind(t, 'ko'), t) + '</section>';
    const st = E.standingsFor(t);
    const done = E.roundsOfKind(t, 'main').filter(r => E.roundComplete(r)).length;
    const total = E.mainRoundTotal(t);
    const reason = (i) => {
      if (i === 0 || !done) return '';
      const up = st[i - 1], lo = st[i];
      const k = E.tiebreakReason(up, lo);
      if (!k) return '';
      const a = esc(player(up.id).name);
      const txt = { omwp: a + ' hatte bei gleichen Punkten die stärkeren Gegner.', gwp: a + ' hat bei gleichen Punkten mehr Spiele gewonnen.', ogwp: 'Gleich viele Punkte wie ' + a + ', dessen Gegner haben aber mehr Spiele gewonnen.', seed: 'Völliger Gleichstand mit ' + a + ', das Los hat entschieden.' }[k];
      return '<span class="tie">' + txt + '</span>';
    };
    let h = '<section class="stack"><div class="section-head"><h1>Tabelle</h1><span class="muted">' + (done ? 'Nach Runde ' + done + ' von ' + total : 'Noch keine Runde beendet') + '</span></div>';
    if (t.config.system === 'teams') h += teamScoreHtml(t);
    h += '<div class="scroll"><table><thead><tr><th>Platz</th><th>Spieler</th><th class="num">Punkte</th><th class="num">Bilanz</th><th class="num">Gegner</th><th class="num hide-sm">Spiele</th><th class="num hide-sm">Gegner-Spiele</th></tr></thead><tbody>' +
      st.map((s, i) => '<tr class="click' + (s.id === prefs.me ? ' me' : '') + (s.dropped ? ' dropped' : '') + '" data-act="player-sheet" data-id="' + esc(s.id) + '"><td class="place">' + s.rank + '</td><td>' + who(s.id, 'sm') + (s.dropped ? ' <span class="muted small">ausgestiegen</span>' : '') + reason(i) + '</td><td class="num"><b>' + s.mp + '</b></td><td class="num">' + recTxt(s) + '</td><td class="num">' + (s.n ? pctTxt(s.omwp) : '–') + '</td><td class="num hide-sm">' + (s.n ? pctTxt(s.gwp) : '–') + '</td><td class="num hide-sm">' + (s.n ? pctTxt(s.ogwp) : '–') + '</td></tr>').join('') +
      '</tbody></table></div><p class="th-note">Sieg 3 Punkte, Unentschieden 1, Freilos zählt als Sieg. Bei Punktgleichheit entscheidet zuerst die Siegquote der Gegner, dann die eigene Quote gewonnener Spiele, dann die der Gegner. So rechnet auch das offizielle Magic-Regelwerk. Tippe auf einen Namen für Details.</p></section>';
    const po = E.roundsOfKind(t, 'playoff');
    if (po.length) h += '<section class="stack"><h2>Finalrunde</h2>' + bracketHtml(po, t) + '</section>';
    return '<div class="stack-l">' + h + '</div>';
  }
  function bracketHtml(rounds, t) {
    if (!rounds.length) return '<div class="empty">Noch nicht ausgelost.</div>';
    return '<div class="bracket">' + rounds.map(r => '<div class="col"><h3>' + esc(r.stage || 'Runde') + '</h3><div class="ms">' + r.matches.map(m => {
      const w = E.winnerOf(m);
      const line = (id, g) => id === BYE ? '<div class="tbd">Freilos</div>' : '<div class="' + (w === id ? 'w' : '') + '">' + token(player(id), 'sm') + '<span>' + esc(player(id).name) + '</span><span class="s">' + (m.res && m.b !== BYE ? g : '') + '</span></div>';
      return '<div class="bm">' + (m.third ? '<div class="tbd">Spiel um Platz 3</div>' : '') + line(m.a, m.res ? m.res.ga : '') + line(m.b, m.res ? m.res.gb : '') + '</div>';
    }).join('') + '</div></div>').join('') + '</div>';
  }

  /* ---------- Sitzplan ---------- */
  function seatsView() {
    const t = S.current;
    if (!t || !t.seating) return liveView();
    const pk = t.phase === 'draft' ? t.draft.pack : 1;
    return '<section class="stack"><h1>Sitzplan</h1><p class="lead">' + (t.phase === 'draft' ? 'Gerade läuft Pack ' + pk + ', weitergeben nach ' + (E.passDirection(pk) === 'left' ? 'links' : 'rechts') + '.' : 'So sitzt ihr beim Draft. Pack 1 und 3 nach links, Pack 2 nach rechts.') + '</p>' + tablesHtml(t, E.passDirection(pk), pk) + '</section>';
  }

  /* ---------- Siegerehrung ---------- */
  function ceremonyPhase(t) {
    const rk = E.finalRanking(t);
    const aw = E.computeAwards(t, rk);
    const host = isHost();
    const pl = (r, cls, medal) => r ? '<div class="pl ' + cls + '">' + (cls === 'p1' ? goldenSau() : token(player(r.id), 'lg')) + '<div class="nm">' + esc(player(r.id).name) + '</div><div class="block">' + medal + '</div></div>' : '<div></div>';
    let h = '<section class="stack-l"><h1>Siegerehrung</h1>' +
      '<div class="podium">' + pl(rk[1], 'p2', '2') + pl(rk[0], 'p1', '1') + pl(rk[2], 'p3', '3') + '</div>' +
      '<p class="champ">Die Goldene Sau ' + new Date(t.createdAt).getFullYear() + ' geht an ' + esc(player(rk[0].id).name) + '!</p>';
    if (t.config.system === 'teams') {
      const s = E.teamScore(t);
      const win = s.A === s.B ? 'Unentschieden zwischen den Teams.' : 'Das Team-Duell gewinnen die ' + esc(t.teams[s.A > s.B ? 'A' : 'B'].name) + '.';
      h += teamScoreHtml(t) + '<p class="lead">' + win + '</p>';
    }
    if (aw.length) {
      h += '<section class="stack"><h2>Spaß-Awards</h2><div class="awards">' + aw.map(awardCard).join('') + '</div></section>';
    }
    h += '<section class="stack"><h2>Endstand</h2><div class="scroll"><table><thead><tr><th>Platz</th><th>Spieler</th><th class="num">Punkte</th><th class="num">Bilanz</th></tr></thead><tbody>' +
      rk.map(r => '<tr class="' + (r.id === prefs.me ? 'me' : '') + '"><td class="place">' + r.place + '</td><td>' + who(r.id, 'sm') + '</td><td class="num">' + r.mp + '</td><td class="num">' + recTxt(r) + '</td></tr>').join('') + '</tbody></table></div></section>';
    h += '<section class="stack"><h2>Reihenfolge für den Rare-Draft</h2><p class="muted">Reihum in dieser Reihenfolge, bis alle Rares und Mythics verteilt sind.</p><ol class="order">' + rk.map(r => '<li>' + who(r.id, 'sm') + '</li>').join('') + '</ol></section>';
    h += '<div class="actions"><button class="btn gold" data-act="make-image">' + icon('image') + 'Ergebnisbild</button>' + (STANDALONE && host ? '<button class="btn ghost" data-act="share-link">' + icon('share') + 'Endstand teilen</button>' : '') + '<button class="btn ghost" data-act="copy-text">' + icon('copy') + 'Als Text kopieren</button>' + (voiceAvailable() ? '<button class="btn ghost" data-act="announce-champ">' + icon('speaker') + 'Sieger ausrufen</button>' : '') + '</div>';
    if (host) h += '<div class="sticky-actions"><button class="btn ghost" data-act="back-rounds">' + icon('back') + 'Runden</button><button class="btn primary big" data-act="finish">' + (t.demo ? 'Probelauf beenden' : 'Turnier abschließen') + '</button></div>' +
      (t.demo ? '' : '<p class="muted small">Beim Abschließen wandert das Turnier in die Ruhmeshalle und die Ewige Tabelle.</p>');
    return h + '</section>';
  }
  function awardCard(a) {
    const A = AWARDS[a.key];
    return '<div class="award"><div class="a-head">' + A.title + '</div><div class="a-box"><span class="who-list">' + a.ids.map(id => esc(player(id).name)).join(', ') + '</span><span>' + esc(A.rule(a)) + '</span><span class="flav">' + esc(A.flavor) + '</span></div></div>';
  }
  let confettiFor = session.get('dsp:confetti');
  function maybeConfetti() {
    const t = S.current;
    if (!t || t.phase !== 'ceremony' || ui.tab !== 'live') { const old = document.querySelector('.confetti'); if (old) old.remove(); return; }
    if (confettiFor === t.id) return;
    confettiFor = t.id; session.set('dsp:confetti', t.id);
    if (window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches) return;
    const box = document.createElement('div');
    box.className = 'confetti';
    const cols = ['#f2d68f', '#ff8fb8', '#5b9be0', '#4fae6f', '#e3584c', '#f3e7c4'];
    for (let i = 0; i < 90; i++) {
      const c = document.createElement('i');
      c.style.left = (Math.random() * 100) + 'vw';
      c.style.background = cols[i % cols.length];
      c.style.setProperty('--dx', ((Math.random() - 0.5) * 30) + 'vw');
      c.style.setProperty('--rot', (Math.random() * 900 - 450) + 'deg');
      c.style.animationDuration = (2.4 + Math.random() * 2.2) + 's';
      c.style.animationDelay = (Math.random() * 0.8) + 's';
      box.appendChild(c);
    }
    document.body.appendChild(box);
    setTimeout(() => box.remove(), 6000);
  }

  /* ---------- Ruhmeshalle ---------- */
  function hallView() {
    const champs = championsList();
    const hist = S.history.filter(h => !h.demo);
    const at = E.allTime(hist);
    let h = '<div class="stack-l"><section class="stack"><h1>Ruhmeshalle</h1><p class="lead">Wer die Goldene Sau holt, bleibt hier für immer verewigt.</p>' +
      (champs.length ? '<ul class="wall">' + champs.map(c => '<li>' + goldenSau() + '<div style="flex:1"><div class="yr">' + c.year + '</div><div class="nm">' + esc(c.name) + '</div><small>' + esc(c.note) + '</small></div>' + (isHost() && c.manual ? '<button class="icon-btn" data-act="hall-del" data-i="' + c.idx + '" aria-label="Eintrag löschen">' + icon('close') + '</button>' : '') + '</li>').join('') + '</ul>'
        : '<div class="empty"><b>Noch keine Goldene Sau vergeben.</b><span>Nach eurem ersten Turnier steht hier der erste Name. Frühere Sieger kannst du unten nachtragen.</span></div>');
    if (isHost() && STANDALONE && hist.length) h += '<p class="banner">Die Ruhmeshalle liegt nur auf diesem Gerät. <button class="btn quiet small" data-act="export">' + icon('download') + 'Sicherung speichern</button></p>';
    if (isHost()) h += '<div class="stack" style="gap:8px"><span class="muted small">Frühere Sieger nachtragen, zum Beispiel vom letzten Jahr</span><form class="champ-form" data-form="add-champ" autocomplete="off"><label class="sr" for="cy">Jahr</label><input type="text" id="cy" inputmode="numeric" placeholder="Jahr" maxlength="4"><label class="sr" for="cn">Name</label><input type="text" id="cn" placeholder="Name" maxlength="24"><button class="btn ghost" type="submit">Eintragen</button></form></div>';
    h += '</section>';
    if (at.table.length) {
      h += '<section class="stack"><h2>Ewige Tabelle</h2><div class="scroll"><table><thead><tr><th>Spieler</th><th class="num">Titel</th><th class="num">Turniere</th><th class="num hide-sm">Podest</th><th class="num">Bilanz</th><th class="num">Quote</th></tr></thead><tbody>' +
        at.table.map(p => '<tr><td><span class="who">' + token(p, 'sm') + '<span class="nm">' + esc(p.name) + '</span></span></td><td class="num">' + (p.titles ? '<b style="color:var(--gold2)">' + p.titles + '</b>' : '0') + '</td><td class="num">' + p.t + '</td><td class="num hide-sm">' + p.podiums + '</td><td class="num">' + p.w + '–' + p.l + (p.d ? '–' + p.d : '') + '</td><td class="num">' + (p.matches ? Math.round(p.pct * 100) + ' %' : '–') + '</td></tr>').join('') +
        '</tbody></table></div><p class="th-note">Sortiert nach Titeln, dann Podestplätzen, dann Siegquote. Freilose zählen hier nicht mit.</p></section>';
    }
    if (at.rivals.length) {
      h += '<section class="stack"><h2>Erzrivalen</h2><div class="awards">' + at.rivals.map(r => {
        const a = at.names.get(r.a), b = at.names.get(r.b);
        return '<div class="award"><div class="a-head">' + esc(a.name) + ' gegen ' + esc(b.name) + '</div><div class="a-box"><span class="who-list" style="font-size:24px">' + r.wa + ' : ' + r.wb + '</span><span>' + r.n + ' Duelle' + (r.d ? ', ' + r.d + ' unentschieden' : '') + '</span></div></div>';
      }).join('') + '</div></section>';
    }
    if (hist.length) {
      h += '<section class="stack"><h2>Alle Turniere</h2>' + hist.slice().reverse().map(x => {
        const name = id => esc((x.players.find(p => p.id === id) || { name: '?' }).name);
        return '<details class="past"><summary><span>' + esc(x.name) + '</span><span class="muted">' + dateLong(x.date) + '</span></summary><div>' +
          '<p class="muted small">' + SYSTEM_NAME[x.system] + ', ' + x.players.length + ' Spieler' + (x.teams ? ', ' + esc(x.teams.A.name) + ' ' + String(x.teams.A.score).replace('.', ',') + ' : ' + String(x.teams.B.score).replace('.', ',') + ' ' + esc(x.teams.B.name) : '') + '</p>' +
          '<ol class="order">' + x.ranking.slice().sort((a, b) => a.place - b.place).map(r => '<li>' + name(r.id) + ' <span class="muted small">' + r.w + '–' + r.l + (r.d ? '–' + r.d : '') + '</span></li>').join('') + '</ol>' +
          (x.awards && x.awards.length ? '<p class="small">' + x.awards.map(a => '<b>' + AWARDS[a.key].title + ':</b> ' + a.ids.map(name).join(', ')).join('<br>') + '</p>' : '') + '</div></details>';
      }).join('') + '</section>';
    }
    return h + '</div>';
  }

  /* ===================== Blätter & Dialoge ===================== */
  function overlay() {
    let h = '';
    if (ui.confirm) h += '<div class="scrim" data-scrim><div class="sheet" role="alertdialog" aria-modal="true" aria-labelledby="cf-h"><h2 id="cf-h">' + esc(ui.confirm.title) + '</h2><p>' + esc(ui.confirm.text) + '</p><div class="actions end"><button class="btn ghost" data-act="confirm-cancel">Abbrechen</button><button class="btn ' + (ui.confirm.danger ? 'danger' : 'primary') + '" data-act="confirm-ok">' + esc(ui.confirm.ok) + '</button></div></div></div>';
    else if (ui.sheet) {
      const body = { settings: settingsSheet, result: resultSheet, player: playerSheet, image: imageSheet, text: textSheet }[ui.sheet.type];
      if (body) h += '<div class="scrim" data-scrim><div class="sheet" role="dialog" aria-modal="true">' + body(ui.sheet) + '</div></div>';
    }
    if (ui.toast && ui.toast.until > Date.now()) h += '<div class="toast" role="status">' + esc(ui.toast.text) + '</div>';
    return h;
  }
  function sheetHead(title) { return '<div class="sheet-head"><h2>' + title + '</h2><button class="icon-btn" data-act="close-sheet" aria-label="Schließen">' + icon('close') + '</button></div>'; }
  function sw(key, title, text) {
    return '<label class="switch"><span class="txt"><b>' + title + '</b><small>' + text + '</small></span><input type="checkbox" data-pref="' + key + '"' + (prefs[key] ? ' checked' : '') + '></label>';
  }
  function settingsSheet() {
    const host = isHost(), t = S.current;
    let share = '';
    if (pf.link) {
      share = '<p class="banner">Du siehst einen geteilten Stand von ' + clock(S.updatedAt) + ' Uhr. Neue Ergebnisse kommen mit dem nächsten Link aus eurer Gruppe.</p><div class="actions"><a class="btn ghost small" href="./">Eigene App öffnen</a></div>';
    } else if (host && STANDALONE) {
      share = '<p class="banner pink">Deine Freunde sehen den Stand über „Teilen“ oben: Die App schickt einen Link mit Sitzplan, Paarungen und Tabelle, zum Beispiel in eure WhatsApp-Gruppe.</p>' +
        '<p class="banner">Tipp: Leg die App auf deinen Startbildschirm, dann läuft sie auch ohne Internet. Auf dem iPhone in Safari über „Teilen“ und „Zum Home-Bildschirm“, auf Android im Browser-Menü über „App installieren“.</p>';
    } else if (host) {
      if (!pf.bridge || !pf.art || pf.mode === 'off') share = '<p class="banner">' + (pf.error ? esc(pf.error) : 'Auf diesem Gerät läuft die App nur lokal. Deine Freunde sehen hier nichts davon.') + '</p>';
      else if (!prefs.share) share = '<p class="banner">Teilen ist aus. Deine Freunde sehen den Stand von ' + (published && published.updatedAt ? clock(published.updatedAt) : 'vorhin') + '.</p>';
      else share = '<p class="banner pink"><b>' + esc(statusInfo().txt) + '.</b> Deine Freunde öffnen einfach den Link dieser App. Den bekommst du über „Teilen“ auf der Seite der App in Claude. Wer keinen Claude-Zugang hat, braucht den öffentlichen Link.' + (pf.mode === 'html' ? ' Nach Änderungen lädt die Seite kurz neu.' : '') + '</p>' + (S.rev > pf.publishedRev ? '<button class="btn ghost small" data-act="share-now">Jetzt teilen</button>' : '');
    } else {
      share = '<p class="banner">Du siehst den Stand von ' + (S.updatedAt ? clock(S.updatedAt) + ' Uhr' : 'eben') + '. Neue Ergebnisse erscheinen, sobald der Turnierleiter sie einträgt. Falls nicht, lade die Seite neu.</p>';
    }
    let h = sheetHead('Einstellungen') + share;
    if (t) h += '<label class="field"><span>Ich bin …</span><select id="me-set" data-me><option value="">Niemand, ich schaue nur</option>' + t.players.map(p => '<option value="' + esc(p.id) + '"' + (p.id === prefs.me ? ' selected' : '') + '>' + esc(p.name) + '</option>').join('') + '</select></label>';
    h += '<div>' + sw('sound', 'Signaltöne', 'Piepen bei Timer-Ende und zum Weitergeben') +
      sw('voice', 'Sprachansagen', voiceAvailable() ? 'Liest Paarungen und das Ende der Zeit vor' : 'Auf diesem Gerät leider nicht verfügbar') +
      (host ? sw('wake', 'Bildschirm anlassen', 'Solange ein Timer läuft, wo das Gerät es erlaubt') : '') +
      (host && pf.art && pf.mode !== 'off' ? sw('share', 'Live teilen', 'Freunde sehen über deinen Link den aktuellen Stand') : '') + '</div>';
    if (voiceAvailable()) h += '<div class="actions"><button class="btn ghost small" data-act="voice-test">' + icon('speaker') + 'Ansage testen</button></div>';
    if (host) {
      h += '<label class="field"><span>Untertitel auf dem Startbildschirm</span><input type="text" id="subtitle" value="' + esc(S.subtitle) + '" maxlength="40" data-subtitle></label>';
      h += '<div class="stack" style="gap:8px"><h3>Sicherung</h3><p class="muted small">Alle Turniere und die Ruhmeshalle als Datei, zum Aufheben oder für ein anderes Gerät.' + (STANDALONE ? ' Die Daten liegen nur in diesem Browser, also lieber nach jedem Turnier sichern.' : '') + '</p><div class="actions"><button class="btn ghost small" data-act="export">' + icon('download') + 'Sicherung speichern</button><label class="btn ghost small" for="imp">Sicherung laden</label><input id="imp" type="file" accept="application/json,.json" class="sr" data-import></div></div>';
      if (t) h += '<div class="stack" style="gap:8px"><h3>Turnier</h3><button class="btn danger" data-act="abort">Turnier abbrechen</button></div>';
    } else if (pf.bridge) {
      h += '<details><summary class="muted small">Du leitest das Turnier?</summary><div class="stack" style="gap:8px;padding-top:8px"><p class="small muted">Für alle eintragen kann nur, wem die App gehört. Du kannst das Turnier aber auf diesem Gerät weiterführen. Deine Freunde sehen davon dann nichts.</p><button class="btn ghost small" data-act="local-host">Auf diesem Gerät leiten</button></div></details>';
    }
    h += '<p class="fine">Inoffizielle Fan-App für eure Draft-Abende. Magic: The Gathering ist eine Marke von Wizards of the Coast.</p>';
    return h;
  }
  function resultSheet(sh) {
    const t = S.current, found = findMatch(sh.m);
    if (!found) return sheetHead('Ergebnis') + '<p>Dieses Match gibt es nicht mehr.</p>';
    const m = found.m, r = found.r;
    const A = player(m.a), B = player(m.b);
    const bo1 = t.config.bestOf === 1, decisive = r.kind !== 'main';
    const opt = (ga, gb, lbl) => '<button class="btn' + (m.res && m.res.ga === ga && m.res.gb === gb ? ' on' : '') + '" data-act="set-result" data-m="' + esc(m.id) + '" data-ga="' + ga + '" data-gb="' + gb + '">' + lbl + '</button>';
    let h = sheetHead((m.third ? 'Spiel um Platz 3' : 'Tisch ' + m.table) + ': Ergebnis') +
      '<div class="res-grid"><div class="res-row"><span>' + token(A, 'sm') + esc(A.name) + ' gewinnt</span><div class="btns">' + (bo1 ? opt(1, 0, '1:0') : opt(2, 0, '2:0') + opt(2, 1, '2:1')) + '</div></div>' +
      '<div class="res-row"><span>' + token(B, 'sm') + esc(B.name) + ' gewinnt</span><div class="btns">' + (bo1 ? opt(0, 1, '1:0') : opt(0, 2, '2:0') + opt(1, 2, '2:1')) + '</div></div>';
    if (!decisive) h += '<div class="res-row"><span>Unentschieden</span><div class="btns">' + (bo1 ? opt(0, 0, 'Remis') : opt(1, 1, '1:1') + opt(0, 0, '0:0')) + '</div></div>';
    h += '</div>';
    if (!bo1) h += '<details><summary class="muted small">Nach Zeit mit nur einem Spiel</summary><div class="res-row" style="padding-top:10px"><div class="btns">' + opt(1, 0, esc(A.name) + ' 1:0') + opt(0, 1, esc(B.name) + ' 1:0') + '</div></div></details>';
    if (decisive) h += '<p class="muted small">In der Finalrunde braucht jedes Match einen Sieger. Steht es nach der Zeit unentschieden, entscheidet ein weiteres Spiel.</p>';
    if (m.res) h += '<button class="btn quiet" data-act="clear-result" data-m="' + esc(m.id) + '">Ergebnis löschen</button>';
    return h;
  }
  function findMatch(id) {
    const t = S.current;
    if (!t) return null;
    for (const r of t.rounds) for (const m of r.matches) if (m.id === id) return { r, m };
    return null;
  }
  function playerSheet(sh) {
    const t = S.current, p = t && t.players.find(x => x.id === sh.id);
    if (!p) return sheetHead('Spieler') + '<p>Nicht gefunden.</p>';
    const st = E.standingsFor(t).find(s => s.id === p.id);
    const games = [];
    t.rounds.forEach(r => r.matches.forEach(m => {
      if (m.a !== p.id && m.b !== p.id) return;
      const title = roundTitle(t, r).main;
      if (m.b === BYE) { games.push('<li><span class="muted">' + esc(title) + '</span> ' + (m.walkover ? 'kampflos gewonnen' : 'Freilos') + '</li>'); return; }
      const opp = m.a === p.id ? m.b : m.a;
      const score = m.res ? (m.a === p.id ? m.res.ga + ':' + m.res.gb : m.res.gb + ':' + m.res.ga) : 'läuft';
      games.push('<li><span class="muted">' + esc(title) + '</span> gegen ' + esc(player(opp).name) + ' <b>' + score + '</b></li>');
    }));
    let h = sheetHead(esc(p.name)) + '<dl class="kv"><dt>Platz</dt><dd>' + st.rank + '</dd><dt>Punkte</dt><dd>' + st.mp + '</dd><dt>Bilanz</dt><dd>' + recTxt(st) + (st.byes ? ', davon ' + st.byes + ' Freilos' : '') + '</dd>' +
      (st.n ? '<dt>Gegner</dt><dd>' + pctTxt(st.omwp) + ' <span class="muted small">Siegquote der Gegner</span></dd><dt>Spiele</dt><dd>' + pctTxt(st.gwp) + ' <span class="muted small">gewonnene Spiele</span></dd><dt>Gegner-Spiele</dt><dd>' + pctTxt(st.ogwp) + '</dd>' : '') + '</dl>' +
      (games.length ? '<ul class="seat-list" style="padding:0">' + games.join('') + '</ul>' : '<p class="muted">Noch keine Matches.</p>');
    if (isHost() && t.phase !== 'ceremony') h += '<button class="btn ' + (p.dropped ? 'ghost' : 'danger') + '" data-act="drop-toggle" data-id="' + esc(p.id) + '">' + (p.dropped ? 'Wieder dabei' : 'Steigt aus') + '</button>';
    return h;
  }
  function canShareFile(sh) {
    if (!STANDALONE || !sh.blob || !navigator.canShare || typeof File === 'undefined') return false;
    try { return navigator.canShare({ files: [new File([sh.blob], sh.fname, { type: 'image/png' })] }); } catch (e) { return false; }
  }
  function imageSheet(sh) {
    if (sh.loading) return sheetHead('Ergebnisbild') + '<p class="lead">Einen Moment, das Bild wird gemalt …</p>';
    const share = canShareFile(sh), save = !!sh.blob && (!!pf.dl || STANDALONE);
    return sheetHead('Ergebnisbild') + '<img class="imgprev" src="' + sh.src + '" alt="Ergebnisbild mit Podest und Endstand">' +
      (share || save ? '<div class="actions">' + (share ? '<button class="btn primary" data-act="image-share">' + icon('share') + 'Teilen</button>' : '') + (save ? '<button class="btn ghost" data-act="image-save">' + icon('download') + 'Speichern</button>' : '') + '</div>' : '') +
      '<p class="muted small">' + (share || save ? 'Oder halte den Finger auf das Bild, um es zu sichern.' : 'Halte den Finger auf das Bild, um es zu sichern, oder mach einen Screenshot.') + '</p>';
  }
  function textSheet(sh) { return sheetHead(esc(sh.title || 'Text')) + '<p class="muted small">' + esc(sh.hint || 'Markiere den Text und kopiere ihn.') + '</p><textarea readonly id="txtout">' + esc(sh.text) + '</textarea>'; }
  function toast(text) {
    ui.toast = { text, until: Date.now() + 2600 };
    render();
    setTimeout(() => { if (ui.toast && ui.toast.until <= Date.now()) { ui.toast = null; const el = document.querySelector('.toast'); if (el) el.remove(); } }, 2700);
  }
  function confirmDo(title, text, ok, run, danger) { ui.confirm = { title, text, ok, run, danger: !!danger }; render(); }

  /* ===================== Abläufe ===================== */
  function updateRoster(s, players) {
    players.forEach(p => {
      const r = s.roster.find(x => x.id === p.id);
      if (r) { r.name = p.name; r.color = p.color; }
      else s.roster.push({ id: p.id, name: p.name, color: p.color });
    });
  }
  function startTournament() {
    const su = ui.setup;
    if (setupValid(su)) return;
    const c = Object.assign({}, su.cfg);
    delete c.roundsTouched; delete c.minutesTouched;
    const players = su.players.map(p => ({ id: p.id, name: p.name, color: p.color, seed: E.randomSeed(), dropped: false, team: c.system === 'teams' ? p.team : null }));
    const t = {
      id: E.uid('t'), name: (su.name || '').trim() || 'MTG Drecksauparty ' + YEAR, createdAt: Date.now(), demo: !!su.demo, config: c, players,
      teams: c.system === 'teams' ? { A: { name: su.teamNames.A || 'Team A' }, B: { name: su.teamNames.B || 'Team B' } } : null,
      phase: c.draftType === 'sealed' ? 'build' : 'seating', seating: null, draft: null, build: null, rounds: [], rr: null, koSlots: null
    };
    const ids = players.map(p => p.id);
    if (c.system === 'roundRobin') t.rr = E.roundRobinSchedule(ids, Math.random);
    if (c.system === 'knockout') t.koSlots = E.knockoutSlots(ids, Math.random);
    if (t.phase === 'seating') t.seating = E.makeSeating(players, c.tables, Math.random, c.system === 'teams');
    else t.build = newTimer(c.buildMinutes);
    ui.setup = null; store.del('dsp:setup'); ui.tab = 'live';
    commit(s => { s.current = t; if (!t.demo) updateRoster(s, players); });
  }
  function pairNext() {
    const t = S.current;
    const last = t.rounds[t.rounds.length - 1];
    if (last && !E.roundComplete(last)) return;
    const plan = E.planNext(t, Math.random);
    if (!plan) {
      commit(s => { s.current.phase = 'ceremony'; });
      ui.tab = 'live';
      const speech = champSpeech(S.current);
      setTimeout(() => { audio.oink(); say(speech); }, 400);
      return;
    }
    if (!plan.matches.length) { toast('Es konnte keine Runde ausgelost werden.'); return; }
    const round = { no: E.roundsOfKind(t, plan.kind).length + 1, kind: plan.kind, stage: plan.stage || null, cut: plan.cut || null, matches: plan.matches, warnings: plan.warnings || [], timer: newTimer(t.config.matchMinutes), createdAt: Date.now() };
    if (plan.kind !== 'main') round.no = t.rounds.length + 1;
    commit(s => { s.current.rounds.push(round); s.current.phase = 'rounds'; });
    ui.tab = 'live';
    say(pairingSpeech(S.current, round));
  }
  function pairingSpeech(t, r) {
    const parts = [roundTitle(t, r).main + '.'];
    r.matches.forEach(m => {
      if (m.b === BYE) parts.push(player(m.a).name + (m.walkover ? ' gewinnt kampflos.' : ' hat spielfrei.'));
      else parts.push((m.third ? 'Spiel um Platz drei' : 'Tisch ' + m.table) + ': ' + player(m.a).name + ' gegen ' + player(m.b).name + '.');
    });
    return parts.join(' ');
  }
  function champSpeech(t) {
    const rk = E.finalRanking(t);
    return 'Die Goldene Sau ' + new Date(t.createdAt).getFullYear() + ' geht an ' + player(rk[0].id).name + '! Herzlichen Glückwunsch!';
  }
  function setResult(mid, ga, gb) {
    commit(s => {
      for (const r of s.current.rounds) for (const m of r.matches) if (m.id === mid) m.res = { ga, gb, gd: 0 };
    });
  }
  function randomResults() {
    commit(s => {
      const r = s.current.rounds[s.current.rounds.length - 1];
      const bo1 = s.current.config.bestOf === 1, decisive = r.kind !== 'main';
      const opts = bo1 ? [[1, 0], [0, 1]] : [[2, 0], [2, 1], [1, 2], [0, 2], [2, 1], [1, 2]].concat(decisive ? [] : [[1, 1]]);
      r.matches.forEach(m => { if (!m.res) { const o = opts[Math.floor(Math.random() * opts.length)]; m.res = { ga: o[0], gb: o[1], gd: 0 }; } });
    });
  }
  function buildImage(t) {
    const rk = E.finalRanking(t), aw = E.computeAwards(t, rk);
    const W = 1080, pad = 84, rowH = 66;
    const awH = aw.length ? 100 + aw.length * 74 : 0;
    const H = 720 + rk.length * rowH + awH + 120;
    const c = document.createElement('canvas');
    c.width = W; c.height = H;
    const g = c.getContext('2d');
    const rr = (x, y, w, h, r) => { g.beginPath(); g.moveTo(x + r, y); g.arcTo(x + w, y, x + w, y + h, r); g.arcTo(x + w, y + h, x, y + h, r); g.arcTo(x, y + h, x, y, r); g.arcTo(x, y, x + w, y, r); g.closePath(); };
    const fit = (txt, font, size, maxW) => { let sz = size; g.font = font.replace('$', sz); while (g.measureText(txt).width > maxW && sz > 18) { sz -= 2; g.font = font.replace('$', sz); } return sz; };
    const gem = (x, y, r, col) => {
      const gr = g.createRadialGradient(x, y, r * 0.2, x, y, r); gr.addColorStop(0, col); gr.addColorStop(0.56, col); gr.addColorStop(1, shade(col, 0.58));
      g.fillStyle = gr; g.beginPath(); g.arc(x, y, r, 0, Math.PI * 2); g.fill();
      g.lineWidth = 3; g.strokeStyle = shade(col, 0.38); g.stroke();
      g.fillStyle = 'rgba(255,255,255,.42)'; g.beginPath(); g.ellipse(x - r * 0.32, y - r * 0.36, r * 0.34, r * 0.2, -0.5, 0, Math.PI * 2); g.fill();
    };
    g.fillStyle = '#16120e'; g.fillRect(0, 0, W, H);
    const bg = g.createRadialGradient(W / 2, -40, 40, W / 2, -40, W * 0.9); bg.addColorStop(0, '#30251a'); bg.addColorStop(1, 'rgba(22,18,14,0)');
    g.fillStyle = bg; g.fillRect(0, 0, W, H);
    rr(22, 22, W - 44, H - 44, 34); g.lineWidth = 4; g.strokeStyle = '#d4ad5a'; g.stroke();
    rr(36, 36, W - 72, H - 72, 24); g.lineWidth = 1.5; g.strokeStyle = 'rgba(242,214,143,.45)'; g.stroke();
    g.textBaseline = 'alphabetic';
    g.fillStyle = '#d4ad5a'; g.font = '700 30px Cinzel, Georgia, serif';
    if ('letterSpacing' in g) g.letterSpacing = '9px';
    g.fillText('MTG', pad, 132);
    if ('letterSpacing' in g) g.letterSpacing = '0px';
    const ts = fit('Drecksauparty', '900 $px "Cinzel Decorative", Cinzel, Georgia, serif', 104, W - 2 * pad);
    const tg = g.createLinearGradient(0, 240 - ts, 0, 244); tg.addColorStop(0, '#fff2c6'); tg.addColorStop(0.5, '#e8c069'); tg.addColorStop(1, '#a9802f');
    g.fillStyle = '#0b0806'; g.fillText('Drecksauparty', pad, 243);
    g.fillStyle = tg; g.fillText('Drecksauparty', pad, 240);
    g.fillStyle = '#d8c9b0'; fit(t.name + ', ' + dateLong(t.createdAt), 'italic 400 $px "Crimson Pro", Georgia, serif', 38, W - 2 * pad);
    g.fillText(t.name + ', ' + dateLong(t.createdAt), pad, 300);
    const y0 = 340;
    rr(pad, y0, W - 2 * pad, 250, 24);
    const pg = g.createLinearGradient(0, y0, 0, y0 + 250); pg.addColorStop(0, '#3b2f1d'); pg.addColorStop(1, '#2a2016');
    g.fillStyle = pg; g.fill(); g.lineWidth = 3; g.strokeStyle = '#d4ad5a'; g.stroke();
    const gx = pad + 46, gy = y0 + 62;
    const grad = g.createLinearGradient(0, gy, 0, gy + 150); grad.addColorStop(0, '#fff0b8'); grad.addColorStop(0.5, '#e2b955'); grad.addColorStop(1, '#a87c22');
    g.fillStyle = '#5a4330'; rr(gx + 8, gy + 128, 154, 28, 6); g.fill();
    g.fillStyle = grad;
    g.beginPath(); g.ellipse(gx + 82, gy + 70, 62, 40, 0, 0, Math.PI * 2); g.fill();
    g.beginPath(); g.arc(gx + 140, gy + 52, 32, 0, Math.PI * 2); g.fill();
    [gx + 40, gx + 62, gx + 104, gx + 124].forEach(x => { rr(x, gy + 92, 18, 40, 8); g.fill(); });
    g.beginPath(); g.moveTo(gx + 128, gy + 26); g.lineTo(gx + 138, gy - 2); g.lineTo(gx + 152, gy + 24); g.fill();
    g.fillStyle = '#f8da7c'; g.beginPath(); g.ellipse(gx + 168, gy + 60, 15, 12, 0, 0, Math.PI * 2); g.fill();
    g.fillStyle = '#7c5510'; [gx + 164, gx + 173].forEach(x => { g.beginPath(); g.arc(x, gy + 60, 2.6, 0, Math.PI * 2); g.fill(); });
    g.fillStyle = '#3f2b0b'; g.beginPath(); g.arc(gx + 146, gy + 42, 4, 0, Math.PI * 2); g.fill();
    const tx = gx + 232;
    g.fillStyle = '#f2d68f'; g.font = 'italic 400 34px "Crimson Pro", Georgia, serif'; g.fillText('Die Goldene Sau geht an', tx, y0 + 98);
    const champ = player(rk[0].id).name;
    g.fillStyle = '#f4ebda'; fit(champ, '700 $px Cinzel, Georgia, serif', 64, W - pad - tx - 30); g.fillText(champ, tx, y0 + 172);
    g.fillStyle = '#a9987f'; g.font = '400 30px "Crimson Pro", Georgia, serif';
    g.fillText(SYSTEM_NAME[t.config.system] + ', ' + rk.length + ' Spieler', tx, y0 + 218);
    let y = y0 + 330;
    g.fillStyle = '#f2d68f'; g.font = '700 40px Cinzel, Georgia, serif'; g.fillText('Endstand', pad, y);
    y += 28;
    rk.forEach((r, i) => {
      const yy = y + i * rowH;
      if (i % 2 === 0) { rr(pad - 14, yy, W - 2 * pad + 28, rowH - 6, 12); g.fillStyle = '#241c15'; g.fill(); }
      const p = player(r.id), col = safeColor(p.color);
      g.fillStyle = r.place === 1 ? '#f2d68f' : '#a9987f'; g.font = '700 30px Cinzel, Georgia, serif'; g.fillText(String(r.place), pad + 4, yy + 42);
      gem(pad + 92, yy + 29, 22, col);
      g.fillStyle = inkFor(col); g.font = '700 16px Cinzel, Georgia, serif'; g.textAlign = 'center'; g.fillText(label(p.name), pad + 92, yy + 35); g.textAlign = 'left';
      g.fillStyle = '#f4ebda'; g.font = '600 34px "Crimson Pro", Georgia, serif'; g.fillText(trunc(p.name, 24), pad + 134, yy + 42);
      g.fillStyle = '#d8c9b0'; g.font = '400 32px "Crimson Pro", Georgia, serif'; g.textAlign = 'right';
      g.fillText(recTxt(r) + (t.config.system === 'knockout' ? '' : '    ' + r.mp + ' P.'), W - pad, yy + 42); g.textAlign = 'left';
    });
    y += rk.length * rowH + 56;
    if (aw.length) {
      g.fillStyle = '#f2d68f'; g.font = '700 40px Cinzel, Georgia, serif'; g.fillText('Spaß-Awards', pad, y);
      y += 60;
      aw.forEach(a => {
        g.fillStyle = '#f2d68f'; g.font = '700 28px Cinzel, Georgia, serif'; g.fillText(AWARDS[a.key].title, pad, y);
        g.fillStyle = '#f4ebda'; const names = a.ids.map(id => player(id).name).join(', ');
        fit(names, '400 32px "Crimson Pro", Georgia, serif'.replace('32px', '$px'), 32, W - pad - (pad + 380));
        g.fillText(names, pad + 380, y);
        y += 74;
      });
    }
    g.fillStyle = '#a9987f'; g.font = 'italic 400 26px "Crimson Pro", Georgia, serif'; g.fillText('MTG Drecksauparty, inoffizielle Fan-App', pad, H - 62);
    return c;
  }
  let imageUrl = null;
  async function makeImage() {
    const t = S.current;
    ui.sheet = { type: 'image', loading: true };
    render();
    await new Promise(r => setTimeout(r, 40));
    try { if (document.fonts) await Promise.all(['900 80px "Cinzel Decorative"', '700 40px Cinzel', '400 30px "Crimson Pro"', 'italic 400 30px "Crimson Pro"', '600 30px "Crimson Pro"'].map(fo => document.fonts.load(fo))); } catch (e) { /* Ersatzschrift */ }
    const c = buildImage(t);
    const blob = await new Promise(res => { try { c.toBlob(res, 'image/png'); } catch (e) { res(null); } });
    const fname = 'mtg-drecksauparty-' + new Date(t.createdAt).getFullYear() + '.png';
    if (!ui.sheet || ui.sheet.type !== 'image') return;
    if (imageUrl) { try { URL.revokeObjectURL(imageUrl); } catch (e) { /* egal */ } }
    imageUrl = blob ? URL.createObjectURL(blob) : null;
    ui.sheet = { type: 'image', src: imageUrl || c.toDataURL('image/png'), blob, fname };
    render();
  }
  function resultText(t) {
    const rk = E.finalRanking(t), aw = E.computeAwards(t, rk);
    const lines = ['🐷 ' + t.name, 'Die Goldene Sau geht an ' + player(rk[0].id).name + '! 🏆', '', 'Endstand:'];
    rk.forEach(r => lines.push(r.place + '. ' + player(r.id).name + ' (' + recTxt(r) + ')'));
    if (t.config.system === 'teams') { const s = E.teamScore(t); lines.push('', t.teams.A.name + ' ' + String(s.A).replace('.', ',') + ' : ' + String(s.B).replace('.', ',') + ' ' + t.teams.B.name); }
    if (aw.length) { lines.push('', 'Spaß-Awards:'); aw.forEach(a => lines.push(AWARDS[a.key].title + ': ' + a.ids.map(id => player(id).name).join(', '))); }
    return lines.join('\n');
  }
  async function copyText() {
    const txt = resultText(S.current);
    try { await navigator.clipboard.writeText(txt); toast('Kopiert. Jetzt einfach in eure Gruppe einfügen.'); }
    catch (e) { ui.sheet = { type: 'text', text: txt, title: 'Ergebnis als Text' }; render(); }
  }
  async function exportBackup() {
    const data = JSON.stringify(S, null, 1);
    if (pf.dl) {
      try { await pf.dl.save({ filename: 'mtg-drecksauparty-sicherung.json', data }); toast('Sicherung gespeichert.'); return; }
      catch (e) { if (e && (e.code === 'declined' || e.code === 'rate_limited')) return; }
    }
    if (STANDALONE) { saveBlob(new Blob([data], { type: 'application/json' }), 'mtg-drecksauparty-sicherung-' + new Date().toISOString().slice(0, 10) + '.json'); return; }
    ui.sheet = { type: 'text', text: data, title: 'Sicherung', hint: 'Kopiere den ganzen Text und speichere ihn als Datei oder Notiz.' };
    render();
  }
  function importBackup(file) {
    const rd = new FileReader();
    rd.onload = () => {
      let data = null;
      try { data = JSON.parse(String(rd.result)); } catch (e) { data = null; }
      if (!data || !data.v || !Array.isArray(data.history)) { ui.sheet = null; toast('Das ist keine Drecksauparty-Sicherung.'); return; }
      confirmDo('Sicherung laden?', 'Der aktuelle Stand auf diesem Gerät wird durch die Sicherung ersetzt (' + data.history.length + ' Turniere).', 'Laden', () => {
        const keep = S.rev;
        S = normalize(data); S.rev = Math.max(keep, data.rev || 0);
        ui.setup = null;
        commit(() => { });
        toast('Sicherung geladen.');
      });
    };
    rd.readAsText(file);
  }

  /* ===================== Eingaben ===================== */
  const ACT = {
    tab(el) { ui.tab = el.dataset.tab; ui.sheet = null; render(); },
    'open-settings'() { ui.sheet = { type: 'settings' }; render(); },
    'close-sheet'() { ui.sheet = null; render(); },
    'confirm-cancel'() { ui.confirm = null; render(); },
    'confirm-ok'() { const c = ui.confirm; ui.confirm = null; render(); if (c && c.run) c.run(); },
    'setup-new'() { ui.setup = newSetup(false); saveSetup(); render(); setTimeout(() => { const el = document.getElementById('np'); if (el) el.focus(); }, 30); },
    'setup-demo'() { ui.setup = newSetup(true); saveSetup(); render(); },
    'setup-cancel'() { confirmDo('Einrichtung abbrechen?', 'Die eingetragenen Spieler und Einstellungen gehen verloren.', 'Abbrechen', () => { ui.setup = null; store.del('dsp:setup'); render(); }, true); },
    'setup-next'() { const su = ui.setup; if (setupValid(su)) return; su.step = Math.min(3, su.step + 1); su.err = ''; syncCfg(su); saveSetup(); ui.tab = 'live'; render(); window.scrollTo(0, 0); },
    'setup-back'() { const su = ui.setup; su.step = Math.max(0, su.step - 1); saveSetup(); render(); window.scrollTo(0, 0); },
    'add-known'(el) {
      const su = ui.setup, r = S.roster.find(x => x.id === el.dataset.id);
      if (!r || su.players.length >= E.MAX_PLAYERS) return;
      const color = su.players.some(p => p.color === r.color) ? nextColor(su.players) : r.color;
      su.players.push({ id: r.id, name: r.name, color, team: null });
      syncCfg(su); saveSetup(); render();
    },
    'remove-player'(el) { const su = ui.setup; su.players.splice(Number(el.dataset.i), 1); syncCfg(su); saveSetup(); render(); },
    'cycle-color'(el) {
      const su = ui.setup, p = su.players[Number(el.dataset.i)];
      const used = new Set(su.players.map(x => x.color));
      let i = COLORS.indexOf(p.color);
      for (let k = 0; k < COLORS.length; k++) { i = (i + 1) % COLORS.length; if (!used.has(COLORS[i]) || k === COLORS.length - 1) break; }
      p.color = COLORS[i]; saveSetup(); render();
    },
    step(el) {
      const su = ui.setup, c = su.cfg, key = el.dataset.key, d = Number(el.dataset.d);
      if (key === 'rounds') { const mx = c.system === 'teams' ? E.maxTeamRounds(su.players) : E.maxRounds(Math.max(2, su.players.length)); c.rounds = clamp(c.rounds + d, 1, mx); c.roundsTouched = true; }
      if (key === 'buildMinutes') c.buildMinutes = clamp(c.buildMinutes + d * 5, 5, 90);
      if (key === 'matchMinutes') { c.matchMinutes = clamp(c.matchMinutes + d * 5, 10, 120); c.minutesTouched = true; }
      saveSetup(); render();
    },
    'team-toggle'(el) { const su = ui.setup, p = su.players.find(x => x.id === el.dataset.id); p.team = p.team === 'A' ? 'B' : 'A'; su.cfg.roundsTouched = false; syncCfgNoTeams(su); saveSetup(); render(); },
    'teams-random'() { const su = ui.setup; randomTeams(su); su.cfg.roundsTouched = false; syncCfg(su); saveSetup(); render(); },
    'start-tournament'() { startTournament(); },
    reseat() { commit(s => { s.current.seating = E.makeSeating(s.current.players, s.current.config.tables, Math.random, s.current.config.system === 'teams'); }); },
    'start-draft'() {
      commit(s => { s.current.phase = 'draft'; s.current.draft = { pack: 1, startedAt: Date.now() }; });
      store.del('dsp:pick');
      say('Pack eins. Nehmt ' + (S.current.config.draftType === 'pickTwo' ? 'zwei Karten' : 'eine Karte') + ' und gebt nach links weiter.');
    },
    'back-seating'() { commit(s => { s.current.phase = 'seating'; }); },
    'next-pack'() {
      const t = S.current;
      if (t.draft.pack < t.config.packs) {
        commit(s => { s.current.draft.pack++; });
        store.del('dsp:pick');
        const pk = S.current.draft.pack;
        say('Pack ' + ['eins', 'zwei', 'drei', 'vier'][pk - 1] + '. Bitte nach ' + (E.passDirection(pk) === 'left' ? 'links' : 'rechts') + ' weitergeben.');
      } else {
        confirmDo('Draft beenden?', 'Alle drei Packs sind durch. Weiter zum Deckbau.', 'Zum Deckbau', () => {
          commit(s => { s.current.phase = 'build'; if (!s.current.build) s.current.build = newTimer(s.current.config.buildMinutes); });
          say('Der Draft ist vorbei. Viel Spaß beim Deckbau!');
        });
      }
    },
    'prev-pack'() { commit(s => { s.current.draft.pack = Math.max(1, s.current.draft.pack - 1); }); store.del('dsp:pick'); },
    'back-draft'() { commit(s => { s.current.phase = 'draft'; }); },
    'pick-toggle'() {
      const t = S.current, st = pickState(t), p = st.p;
      if (p.running) { p.left = Math.max(0, p.endsAt - Date.now()); p.running = false; }
      else { p.endsAt = Date.now() + p.left; p.running = true; p.started = true; }
      store.set('dsp:pick', p); render(); wakeCheck();
    },
    'pick-next'() {
      const t = S.current, st = pickState(t), p = st.p;
      p.idx++; p.beep = null;
      if (p.idx >= st.times.length) { p.running = false; p.left = 0; }
      else { p.left = st.times[p.idx] * 1000; if (p.running) p.endsAt = Date.now() + p.left; }
      store.set('dsp:pick', p); render();
    },
    'pick-reset'() { store.del('dsp:pick'); render(); },
    timer(el) {
      const key = el.dataset.key, op = el.dataset.op;
      let first = false;
      commit(s => {
        const t = s.current;
        const tm = key === 'build' ? t.build : t.rounds[t.rounds.length - 1].timer;
        first = op === 'start' && !tm.started;
        timerOp(tm, op);
      });
      if (first) {
        const t = S.current;
        const mins = Math.round(timerRemaining(key === 'build' ? t.build : t.rounds[t.rounds.length - 1].timer) / 60000);
        say(key === 'build' ? 'Der Deckbau läuft. Ihr habt ' + mins + ' Minuten.' : 'Die Zeit läuft. ' + mins + ' Minuten, viel Glück!');
      }
      wakeCheck();
    },
    'pair-next'() { pairNext(); },
    'close-round'() { pairNext(); },
    repair() {
      confirmDo('Runde neu auslosen?', 'Die aktuellen Paarungen werden verworfen und neu ausgelost.', 'Neu auslosen', () => {
        commit(s => {
          const t = s.current;
          const r = t.rounds.pop();
          if (r && r.kind === 'ko') t.koSlots = E.knockoutSlots(t.players.map(p => p.id), Math.random);
          if (!t.rounds.length) t.phase = 'build';
        }, { local: true });
        pairNext();
      });
    },
    'enter-result'(el) { ui.sheet = { type: 'result', m: el.dataset.m }; render(); },
    'set-result'(el) { ui.sheet = null; setResult(el.dataset.m, Number(el.dataset.ga), Number(el.dataset.gb)); },
    'clear-result'(el) { ui.sheet = null; commit(s => { for (const r of s.current.rounds) for (const m of r.matches) if (m.id === el.dataset.m) m.res = null; }); },
    'random-results'() { randomResults(); },
    announce() { const t = S.current; say(pairingSpeech(t, t.rounds[t.rounds.length - 1]), true); },
    'announce-champ'() { audio.oink(); say(champSpeech(S.current), true); },
    'player-sheet'(el) { ui.sheet = { type: 'player', id: el.dataset.id }; render(); },
    'drop-toggle'(el) {
      const id = el.dataset.id, p = S.current.players.find(x => x.id === id);
      const run = () => {
        ui.sheet = null;
        commit(s => {
          const t = s.current, pp = t.players.find(x => x.id === id);
          pp.dropped = !pp.dropped;
          if (pp.dropped) {
            const r = t.rounds[t.rounds.length - 1], g = t.config.bestOf === 1 ? 1 : 2;
            if (r) r.matches.forEach(m => { if (!m.res && m.b !== BYE && (m.a === id || m.b === id)) m.res = m.a === id ? { ga: 0, gb: g, gd: 0, walkover: true } : { ga: g, gb: 0, gd: 0, walkover: true }; });
          }
        });
      };
      if (p.dropped) run();
      else confirmDo(p.name + ' steigt aus?', 'Er oder sie wird nicht mehr ausgelost. Ein offenes Match in dieser Runde zählt für den Gegner als kampfloser Sieg.', 'Steigt aus', run, true);
    },
    'back-rounds'() { commit(s => { s.current.phase = 'rounds'; }); },
    finish() {
      const t = S.current;
      if (t.demo) { commit(s => { s.current = null; }); ui.tab = 'live'; toast('Probelauf beendet.'); return; }
      confirmDo('Turnier abschließen?', 'Das Turnier wandert in die Ruhmeshalle. Danach lassen sich die Ergebnisse nicht mehr ändern.', 'Abschließen', () => {
        const sum = E.summarize(S.current);
        commit(s => { s.history.push(sum); s.current = null; });
        ui.tab = 'hall'; render();
      });
    },
    'make-image'() { makeImage(); },
    'share-link'() { shareLink(); },
    'image-share'() {
      const sh = ui.sheet;
      if (!sh || !sh.blob) return;
      navigator.share({ files: [new File([sh.blob], sh.fname, { type: 'image/png' })], title: 'MTG Drecksauparty' }).catch(e => { if (!e || e.name !== 'AbortError') toast('Teilen ging nicht. Speichere das Bild stattdessen.'); });
    },
    'image-save'() { const sh = ui.sheet; if (sh && sh.blob) saveBlob(sh.blob, sh.fname); },
    'copy-text'() { copyText(); },
    export() { exportBackup(); },
    abort() {
      confirmDo('Turnier abbrechen?', 'Das laufende Turnier wird gelöscht und nicht in der Ruhmeshalle gespeichert.', 'Turnier löschen', () => { ui.sheet = null; commit(s => { s.current = null; }); ui.tab = 'live'; render(); }, true);
    },
    'share-now'() { pf.unshared = false; publishNow(true); render(); },
    'voice-test'() { say('Hier spricht die Drecksauparty. Runde eins ist ausgelost.', true); },
    'local-host'() { store.set('dsp:localHost', true); role = 'host'; pf.mode = 'off'; pf.status = 'local'; ui.sheet = null; adoptLocal(); render(); },
    'hall-del'(el) { const i = Number(el.dataset.i); commit(s => { s.pastChampions.splice(i, 1); }); }
  };
  function syncCfgNoTeams(su) {
    const c = su.cfg, mx = Math.max(1, E.maxTeamRounds(su.players));
    if (!c.roundsTouched) c.rounds = mx;
    c.rounds = clamp(c.rounds, 1, mx);
  }

  document.addEventListener('click', e => {
    audio.unlock();
    if (e.target.hasAttribute && e.target.hasAttribute('data-scrim')) { if (ui.confirm) ui.confirm = null; else ui.sheet = null; render(); return; }
    const el = e.target.closest('[data-act]');
    if (!el || el.disabled) return;
    const fn = ACT[el.dataset.act];
    if (!fn) return;
    e.preventDefault();
    fn(el, e);
  });
  document.addEventListener('submit', e => {
    const f = e.target;
    e.preventDefault();
    if (f.dataset.form === 'add-player') {
      const su = ui.setup, inp = document.getElementById('np');
      const name = (inp.value || '').trim().replace(/\s+/g, ' ');
      if (!name) return;
      if (su.players.some(p => p.name.toLowerCase() === name.toLowerCase())) { su.err = name + ' ist schon dabei. Gib zum Beispiel den Nachnamen dazu.'; render(); return; }
      if (su.players.length >= E.MAX_PLAYERS) return;
      const known = S.roster.find(r => r.name.toLowerCase() === name.toLowerCase() && !su.players.some(p => p.id === r.id));
      su.players.push({ id: known ? known.id : E.uid('p'), name: known ? known.name : name, color: known && !su.players.some(p => p.color === known.color) ? known.color : nextColor(su.players), team: null });
      su.err = ''; syncCfg(su); saveSetup(); render();
      const el = document.getElementById('np'); if (el) { el.value = ''; el.focus(); }
    }
    if (f.dataset.form === 'add-champ') {
      const y = Number((document.getElementById('cy').value || '').trim()), n = (document.getElementById('cn').value || '').trim();
      if (!(y >= 1993 && y <= YEAR + 1) || !n) { toast('Bitte Jahr und Namen eintragen.'); return; }
      commit(s => { s.pastChampions.push({ year: y, name: n.slice(0, 24) }); });
    }
  });
  document.addEventListener('change', e => {
    const el = e.target;
    if (el.dataset.cfg && ui.setup) {
      const su = ui.setup, c = su.cfg, key = el.dataset.cfg;
      let v = el.value;
      if (key === 'packSize' || key === 'tables' || key === 'bestOf') v = Number(v);
      if (key === 'thirdPlace') v = v === 'true';
      c[key] = v;
      if (key === 'system') c.roundsTouched = false;
      if (key === 'bestOf' && !c.minutesTouched) c.matchMinutes = v === 1 ? 25 : 50;
      syncCfg(su); saveSetup(); render();
    }
    if (el.hasAttribute('data-me')) { prefs.me = el.value || null; savePrefs(); render(); }
    if (el.dataset.pref) {
      prefs[el.dataset.pref] = el.checked; savePrefs();
      if (el.dataset.pref === 'wake') wakeCheck();
      if (el.dataset.pref === 'share' && el.checked) schedulePublish(300);
      updateStatus(); render();
    }
    if (el.hasAttribute('data-import') && el.files && el.files[0]) importBackup(el.files[0]);
    if (el.hasAttribute('data-subtitle')) { const v = el.value.trim().slice(0, 40) || 'Booster Draft'; commit(s => { s.subtitle = v; }); }
  });
  document.addEventListener('input', e => {
    const el = e.target;
    if (el.id === 'tname' && ui.setup) { ui.setup.name = el.value; saveSetup(); }
    if (el.dataset.teamName && ui.setup) { ui.setup.teamNames[el.dataset.teamName] = el.value; saveSetup(); }
  });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && (ui.sheet || ui.confirm)) { ui.sheet = null; ui.confirm = null; render(); }
  });

  /* ===================== Start ===================== */
  const hot = window.claude && window.claude.hot;
  if (hot && typeof hot.snapshot === 'function') { try { hot.snapshot(() => uiSnapshot()); } catch (e) { /* egal */ } }
  if (hot && typeof hot.ready === 'function') hot.ready(start);
  else start((hot && hot.data) || {});
})();
