// 반지름 1인 원판을 한 점에서 뻗는 n개의 칼선으로 나눠 넓이와 토핑을 함께 맞춘다
(function (g) {
  const TAU = Math.PI * 2, BINS = 720, mod = x => ((x % TAU) + TAU) % TAU;
  // 원판을 고르게 덮는 점들. topping(x, y)는 0~1
  function sample(topping, G = 150) { const x = [], y = [], t = []; for (let j = 0; j < G; j++) for (let i = 0; i < G; i++) { const u = (i + .5) / G * 2 - 1, v = (j + .5) / G * 2 - 1; if (u * u + v * v < 1) { x.push(u); y.push(v); t.push(topping(u, v)); } } const s = t.reduce((a, b) => a + b, 0); return { x: Float64Array.from(x), y: Float64Array.from(y), t: Float64Array.from(t), n: x.length, sum: s }; }
  // 점 p에서 본 각도 0부터의 누적 넓이와 토핑
  function sweep(D, p) { const A = new Float64Array(BINS + 1), T = new Float64Array(BINS + 1), k = BINS / TAU; for (let i = 0; i < D.n; i++) { let b = Math.floor(mod(Math.atan2(D.y[i] - p[1], D.x[i] - p[0])) * k); if (b >= BINS) b = 0; A[b + 1]++; T[b + 1] += D.t[i]; } for (let i = 1; i <= BINS; i++) { A[i] += A[i - 1]; T[i] += T[i - 1]; } const s = D.sum || 1; for (let i = 0; i <= BINS; i++) { A[i] /= D.n; T[i] /= s; } return { A, T }; }
  const at = (C, a) => { const q = mod(a) / TAU * BINS, i = Math.min(BINS - 1, Math.floor(q)); return C[i] + (C[i + 1] - C[i]) * (q - i); };
  const part = (C, a, b) => { const v = at(C, b) - at(C, a); return v < 0 ? v + 1 : v; };
  const shares = (S, cuts) => cuts.map((a, i) => { const b = cuts[(i + 1) % cuts.length]; return { area: part(S.A, a, b), top: part(S.T, a, b) }; });
  const cost = (S, cuts, n) => { let c = 0; for (const s of shares(S, cuts)) c += (s.area - 1 / n) ** 2 + (s.top - 1 / n) ** 2; return c * n * n; };
  // 넓이가 같은 칼선에서 시작해 이웃한 두 조각만 보며 각도를 고친다
  function angles(S, n, start) {
    const cuts = [mod(start)]; for (let i = 1, a = start; i < n; i++) { let lo = a, hi = a + TAU; for (let k = 0; k < 24; k++) { const m = (lo + hi) / 2; (m - a >= TAU - 1e-9 ? 1 : part(S.A, a, m)) < 1 / n ? lo = m : hi = m; } a = (lo + hi) / 2; cuts.push(mod(a)); } return polish(S, n, cuts);
  }
  function polish(S, n, cuts, h0 = .2) { let c = cost(S, cuts, n); for (let h = h0; h > .002; h /= 2) for (let go = 0, moved = true; moved && go < 12; go++) { moved = false; for (let i = 0; i < n; i++) for (const d of [h, -h]) { const o = cuts[i], prev = cuts[(i + n - 1) % n], next = cuts[(i + 1) % n], w = mod(next - prev) || TAU, u = mod(o + d - prev); if (u < .12 || u > w - .12) continue; cuts[i] = mod(o + d); const e = cost(S, cuts, n); if (e < c - 1e-12) { c = e; moved = true; } else cuts[i] = o; } } return { cuts, c }; }
  // 두 조각은 곧은 칼선 하나. 어느 방향이든 넓이를 반으로 자르는 선을 돌리면 토핑도 반이 되는 곳이 있다(햄 샌드위치 정리)
  function two(D) {
    const f = a => { const nx = -Math.sin(a), ny = Math.cos(a), v = Array.from({ length: D.n }, (_, i) => D.x[i] * nx + D.y[i] * ny), s = Float64Array.from(v).sort(), m = (s[(D.n >> 1) - 1] + s[D.n >> 1]) / 2; let t = 0; for (let i = 0; i < D.n; i++) if (v[i] > m) t += D.t[i]; return { a, m, top: D.sum ? t / D.sum : .5 }; };
    let l = f(0), best = l; const sg = Math.sign(l.top - .5); for (let i = 1; i <= 24 && sg; i++) { const r = f(Math.PI * i / 24); if (Math.abs(r.top - .5) < Math.abs(best.top - .5)) best = r; if (Math.sign(r.top - .5) !== sg) { let hi = r; for (let k = 0; k < 14; k++) { const q = f((l.a + hi.a) / 2); if (Math.abs(q.top - .5) < Math.abs(best.top - .5)) best = q; Math.sign(q.top - .5) === sg ? l = q : hi = q; } break; } l = r; }
    return { p: [-Math.sin(best.a) * best.m, Math.cos(best.a) * best.m], cuts: [mod(best.a), mod(best.a + Math.PI)], shares: [{ area: .5, top: best.top }, { area: .5, top: 1 - best.top }] };
  }
  const RMAX = .65; // 칼선이 모이는 점은 가운데에서 반지름의 65%까지만
  // 중심점과 모든 각도를 한꺼번에 고친다(레벤버그-마쿼트). 나머지는 조각마다 (넓이 - 1/n), (토핑 - 1/n)
  function refine(D, n, s) {
    const res = (S, c) => shares(S, c).flatMap(q => [(q.area - 1 / n) * n, D.sum ? (q.top - 1 / n) * n : 0]), sq = r => r.reduce((a, b) => a + b * b, 0), okay = c => c.every((a, i) => mod(c[(i + 1) % n] - a) > .15);
    let p = s.p, c = [...s.cuts], S = sweep(D, p), r = res(S, c), e = sq(r), lam = .01;
    for (let it = 0; it < 14 && e > 1e-5; it++) {
      const J = [], h = .02; for (const [u, v] of [[h, 0], [0, h]]) { const a = res(sweep(D, [p[0] + u, p[1] + v]), c), b = res(sweep(D, [p[0] - u, p[1] - v]), c); J.push(a.map((x, i) => (x - b[i]) / (2 * h))); }
      for (let i = 0; i < n; i++) { const a = [...c], b = [...c]; a[i] += h; b[i] -= h; const x = res(S, a), y = res(S, b); J.push(x.map((q, k) => (q - y[k]) / (2 * h))); }
      const m = J.length, H = J.map(a => J.map(b => a.reduce((q, x, k) => q + x * b[k], 0))), b = J.map(a => -a.reduce((q, x, k) => q + x * r[k], 0)); let done = false;
      for (let k = 0; k < 5 && !done; k++) { const d = solve(H.map((q, i) => q.map((x, j) => i === j ? x * (1 + lam) + 1e-6 : x)), b), z = Math.min(1, .35 / Math.max(...d.map(Math.abs))), P = [p[0] + d[0] * z, p[1] + d[1] * z], R = Math.hypot(...P); if (R > RMAX) { P[0] *= RMAX / R; P[1] *= RMAX / R; } const C = c.map((a, i) => a + d[i + 2] * z); if (okay(C)) { const S2 = sweep(D, P), r2 = res(S2, C), e2 = sq(r2); if (e2 < e) { if (e - e2 < 1e-7) it = 99; [p, c, S, r, e] = [P, C, S2, r2, e2]; lam = Math.max(1e-5, lam / 5); done = true; continue; } } lam *= 6; } if (!done) break;
    }
    return { p, cuts: c.map(mod), c: e, S };
  }
  function solve(A, b) { const n = b.length, M = A.map((r, i) => [...r, b[i]]); for (let i = 0; i < n; i++) { let k = i; for (let j = i + 1; j < n; j++) if (Math.abs(M[j][i]) > Math.abs(M[k][i])) k = j; [M[i], M[k]] = [M[k], M[i]]; for (let j = i + 1; j < n; j++) { const f = M[j][i] / M[i][i]; for (let q = i; q <= n; q++) M[j][q] -= f * M[i][q]; } } const x = Array(n).fill(0); for (let i = n - 1; i >= 0; i--) { x[i] = M[i][n]; for (let j = i + 1; j < n; j++) x[i] -= M[i][j] * x[j]; x[i] /= M[i][i]; } return x; }
  function fair(D, n) {
    if (n === 2) return two(D); const seeds = [];
    for (const r of [0, .2]) for (let k = 0; k < (r ? 6 : 1); k++) { const p = [r * Math.cos(k * TAU / 6), r * Math.sin(k * TAU / 6)], S = sweep(D, p); for (let i = 0; i < 4; i++) seeds.push({ ...angles(S, n, TAU / n * i / 4), p }); }
    seeds.sort((a, b) => a.c - b.c); let top = null; for (const s of seeds.slice(0, 14)) { const r = refine(D, n, s); if (!top || r.c < top.c) top = r; if (top.c < 2e-4) break; }
    const cuts = [...top.cuts].sort((a, b) => a - b); return { p: top.p, cuts, shares: shares(top.S, cuts) };
  }
  // 평소처럼: 한가운데에서 같은 각도로
  function usual(D, n, a0 = -Math.PI / 2) { const S = sweep(D, [0, 0]), cuts = Array.from({ length: n }, (_, i) => mod(a0 + TAU * i / n)).sort((a, b) => a - b); return { p: [0, 0], cuts, shares: shares(S, cuts) }; }
  const gap = (r, k) => Math.max(...r.shares.map(s => s[k])) - Math.min(...r.shares.map(s => s[k]));
  // 칼선이 가장자리에 닿는 점
  const edge = (p, a) => { const c = Math.cos(a), s = Math.sin(a), b = p[0] * c + p[1] * s, r = -b + Math.sqrt(b * b + 1 - p[0] ** 2 - p[1] ** 2); return [p[0] + r * c, p[1] + r * s]; };
  const api = { sample, fair, usual, gap, edge, mod, TAU }; if (typeof module !== 'undefined') module.exports = api; else g.SLICE = api;
})(this);
