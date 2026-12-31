#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""turan_sharp.py --- 核实「无序对尾界在每个尺度上都是下确界（尖锐）」

背景（早先内部笔记中的猜测；笔记未随仓库提供）:
  我们的界用无序对尾界  P(t) := #{i<j : h_ij < t}  >=  N(1 - θ t^{-3}),  t ∈ [θ^{1/3}, 1],
  其中 θ = π/√18 (Hales), h_ij = |x_i - x_j|/2. 笔记曾推测该尾界"图论最优但几何不可实现"
  (理由: 二聚体的卫星点必须距其余所有点 >= 2, 而密度 θ 的密堆积覆盖半径只有 √2 < 2),
  并期望量化这一障碍可改进 2.5–3 倍.

本脚本 (配合下面的解析论证) 证明这个推测**不成立**: 尾界在每个尺度 t0 上都是下确界.

ε-二聚体族. 周期盒 |Λ| = N V_1 (V_1 = 4π/3) 内放 fcc 晶格 (n^3 个惯用胞, c0 = 4n^3 个代表点,
最近邻距 d = a/√2, a = L/n, L = (N V_1)^{1/3}), 给其中 c2 = N - c0 个代表点各加一个卫星
    y = x + ρ v,   ρ = t0 δ/2,   δ := d/(2 t0) - 1 > 0,
v 是任意单位向量. 则 (最小像距离)
  (a) 代表-代表:         >= d       = 2 t0 (1+δ)     >  2 t0
  (b) 卫星-代表 (非配对): >= d - ρ   = 2 t0 (1+3δ/4)   >= 2 t0
  (c) 卫星-卫星:         >= d - 2ρ  = 2 t0 (1+δ/2)    >= 2 t0
  (d) 二聚体:             = ρ       = t0 δ/2         <  2 t0
故尺度 t0 的图 G_{t0} 恰有 c2 条边, 而 c0 = θ N/(t0(1+δ))^3, 即
    P(t0) = c2 = N(1 - θ/(t0(1+δ))^3)  --(δ->0)-->  N(1 - θ/t0^3) = 尾界.
δ -> 0 需要 c2/c0 -> 0, 即 n -> ∞ (δ ~ θ c2/(3 c0 t0^3)); 文档里 η_* ≈ 0.34 的估计是错的,
正确值是 η_* = θ (上确界, 不取到; t0 = θ^{1/3} 时由 fcc 晶体**取到**, P = 0 = 尾界).

真正的原因: 取到 (逼近) 尾界的构型**不是低能构型** —— 它的 c2 对全聚在 h = ρ/2 ≈ 0,
而 F(h) >= (1-2h)^5/30, 故 E/N >= (c2/N)(1-2h)^5/30; 在 t0 = 1 时这给出
E/N >= (1-θ)/30 = 8.65e-3, 是当前双精度值 c_* = 1.03e-5（未认证）的 840 倍、bcc 晶体 E_Coul 的 3.1 倍.
所以 89–127 倍差距是**结晶型困难** (低能构型的 P(t) 远大于尾界), 不是"带卫星的堆积密度"问题.
"""
import time
import numpy as np
from scipy.spatial import cKDTree
import ln_overlap5 as L

V1 = 4*np.pi/3
THETA = np.pi/np.sqrt(18.0)
T0MIN = THETA**(1.0/3.0)
CSTAR = 1.030398e-5      # 当前最优双精度值 (定理 J, ln_overlap5_final.py; 未认证, 认证下界见 rigorous_cert.py)
BCC_EC = 2.769e-3        # bcc 晶体的 E_Coul(n-1) (= 战略上限 δ_R <= 4.46e-3 对应的 c)


def fcc_sites(n, a):
    """n^3 个惯用胞的 fcc 晶格 (盒边 n*a), 返回 4n^3 个点."""
    base = np.array([[0, 0, 0], [.5, .5, 0], [.5, 0, .5], [0, .5, .5]])
    g = np.arange(n, dtype=float)
    cells = np.stack(np.meshgrid(g, g, g, indexing="ij"), axis=-1).reshape(-1, 3)
    return (cells[:, None, :]*a + base[None, :, :]*a).reshape(-1, 3)


def family(n, t0, extra=1, seed=1):
    """ε-二聚体族 (尺度 t0). N = ceil(c0 t0^3/θ) + extra 保证 δ > 0 且 c2 = N - c0 >= 0."""
    c0 = 4*n**3
    N = int(np.ceil(c0*t0**3/THETA - 1e-9)) + extra
    Lbox = (N*V1)**(1.0/3.0)
    a = Lbox/n
    d = a/np.sqrt(2.0)
    delta = d/(2*t0) - 1.0
    rho = t0*delta/2.0
    sites = fcc_sites(n, a)
    assert len(sites) == c0, (len(sites), c0)
    c2 = N - c0
    if c2 == 0:            # 纯 fcc 晶体 (t0 = θ^{1/3}, N = c0): 精确地 δ = 0, ρ = 0
        delta = 0.0; rho = 0.0
    partner = np.full(c0, -1, dtype=np.int64)
    if c2 > 0:
        rng = np.random.default_rng(seed)
        pick = rng.choice(c0, size=c2, replace=False)
        v = rng.normal(size=(c2, 3)); v /= np.linalg.norm(v, axis=1)[:, None]
        sat = sites[pick] + rho*v
        X = np.vstack([sites, sat]) % Lbox
        partner[pick] = np.arange(c2)
    else:
        pick = np.zeros(0, dtype=np.int64)
        X = sites % Lbox
    return dict(n=n, N=N, c0=c0, c2=c2, d=d, delta=delta, rho=rho, t0=t0,
                Lbox=Lbox, a=a, X=X, pick=pick, partner=partner)


def classify(fam, R):
    """半径 R 内全部对 (最小像距离) 及其分类.
    类别: 0 = 代表-代表, 1 = 二聚体(配对), 2 = 卫星-代表(非配对), 3 = 卫星-卫星."""
    X = fam["X"]; Lbox = fam["Lbox"]; c0 = fam["c0"]
    tree = cKDTree(X, boxsize=Lbox)
    pr = tree.query_pairs(R, output_type="ndarray")
    if len(pr) == 0:
        return pr, np.zeros(0), np.zeros(0, dtype=int)
    D = X[pr[:, 0]] - X[pr[:, 1]]
    D -= Lbox*np.round(D/Lbox)
    dist = np.linalg.norm(D, axis=1)
    i = np.minimum(pr[:, 0], pr[:, 1]); j = np.maximum(pr[:, 0], pr[:, 1])
    cls = np.full(len(pr), 3, dtype=int)
    cls[(i < c0) & (j < c0)] = 0
    sat_rep = (i < c0) & (j >= c0)
    ii = np.where(i < c0, i, 0)
    is_dimer = sat_rep & (fam["partner"][ii] == j - c0)
    cls[sat_rep & ~is_dimer] = 2
    cls[is_dimer] = 1
    return pr, dist, cls


def check(fam, tol=1e-9):
    """核查 (a)-(d) 并统计 P(t0)."""
    t0 = fam["t0"]; c2 = fam["c2"]; rho = fam["rho"]; d = fam["d"]
    Rbig = 2*t0*(1 + 2*fam["delta"]) + 1e-9
    pr, dist, cls = classify(fam, Rbig)
    res = dict(P=int(np.sum(dist < 2*t0*(1.0 - 1e-12))),
               Pclosed=int(np.sum(dist <= 2*t0*(1.0 + 1e-12))), ndim=int(np.sum(cls == 1)),
               nrep=int(np.sum(cls == 0)), nsatrep=int(np.sum(cls == 2)),
               nsatsat=int(np.sum(cls == 3)))
    def mn(k):
        s = dist[cls == k]
        return float(s.min()) if s.size else np.inf
    def mx(k):
        s = dist[cls == k]
        return float(s.max()) if s.size else 0.0
    res["dmin_rep"] = mn(0); res["dmin_satrep"] = mn(2); res["dmin_satsat"] = mn(3)
    res["dmax_dimer"] = mx(1)
    res["dmin_other"] = min(res["dmin_rep"], res["dmin_satrep"], res["dmin_satsat"])
    res["th_rep"] = d; res["th_satrep"] = d - rho; res["th_satsat"] = d - 2*rho
    res["ok_edges"] = (res["P"] == c2) and (res["ndim"] == c2)
    res["ok_sep"] = res["dmin_other"] >= 2*t0 - tol
    res["ok_dimer"] = res["dmax_dimer"] < 2*t0
    return res


def profile(fam, ts):
    """P(t) = #{距离 < 2t 的对} 在一串尺度上的值 (同一个构型)."""
    tree = cKDTree(fam["X"], boxsize=fam["Lbox"])
    return np.array([len(tree.query_pairs(2*t, output_type="ndarray")) for t in ts])


def energy_lb(fam, Fnn):
    """E/N = (1/N) Σ_{i<j} F(h_ij) 的严格下界: 只计 c2 个二聚体 (h=ρ/2) 与 6c0 个晶格最近邻 (h=d/2).
    用 F(h) >= (1-2h)^5/30 (h<=1/2): |z|<=1-r-2h 上 α_r(z)=α_r(z-a)=1, 故 Ψ(r,h) >= (4π/3)(1-r-2h)^3."""
    N = fam["N"]; c2 = fam["c2"]; c0 = fam["c0"]
    hd = fam["rho"]/2.0
    Fd = (1.0 - 2*hd)**5/30.0 if hd < 0.5 else 0.0
    return (c2/N)*Fd + (6*c0/N)*Fnn, Fd


def F0(nr=240, nrho=4000, rmax=None):
    """同心极限 F(0) = (1/2π)∫ r Ψ(r,0) dr, Ψ(r,0) = 4π∫ρ^2 (2α_r(ρ)-1)_+^2 dρ."""
    if rmax is None: rmax = L.RMAX
    def Psi0(r):
        rho = (np.arange(nrho) + 0.5)*(1.0 + r)/nrho
        al = L.alpha_r(r, rho)
        return 4*np.pi*float(np.sum(rho**2*np.maximum(2*al - 1.0, 0.0)**2)*(1.0 + r)/nrho)
    rs = np.linspace(0.0, rmax, nr + 1)
    g = np.array([r*Psi0(r) for r in rs])
    return float(np.trapezoid(g, rs))/(2*np.pi)


def check_pair_ineq(n=400000, seed=7):
    """核查框架用的逐点不等式 (Σα_i - 1)^2 >= Σ_{i<j}(α_i+α_j-1)_+^2 (α_i ∈ [0,1])."""
    rng = np.random.default_rng(seed)
    bad = 0; worst = 0.0
    for k in (2, 3, 4, 6, 8):
        al = rng.random((n//5, k)); A = al.sum(axis=1)
        lhs = (A - 1.0)**2; rhs = np.zeros(len(al))
        for i in range(k):
            for j in range(i+1, k):
                rhs += np.maximum(al[:, i] + al[:, j] - 1.0, 0.0)**2
        viol = rhs > lhs + 1e-12
        bad += int(np.sum(viol))
        if viol.any(): worst = max(worst, float((rhs - lhs)[viol].max()))
    # 网格型 (k=4, α ∈ {0,0.1,...,1})
    g = np.round(np.arange(0.0, 1.01, 0.1), 1)
    G = np.stack(np.meshgrid(g, g, g, g, indexing="ij"), axis=-1).reshape(-1, 4)
    A = G.sum(axis=1); lhs = (A - 1.0)**2; rhs = np.zeros(len(G))
    for i in range(4):
        for j in range(i+1, 4):
            rhs += np.maximum(G[:, i] + G[:, j] - 1.0, 0.0)**2
    viol = rhs > lhs + 1e-12
    bad += int(np.sum(viol))
    if viol.any(): worst = max(worst, float((rhs - lhs)[viol].max()))
    return bad, worst, len(G)


if __name__ == "__main__":
    T0 = time.time()
    print("="*78)
    print("A. ε-二聚体族: 尺度 t0 的边数 P(t0) vs 尾界 N(1-θ/t0^3)   [n=8, c0=2048]")
    print("   %-8s %-7s %-6s %-6s %-10s %-10s %-7s %-9s %-9s %-7s" % (
        "t0", "N", "c0", "c2", "δ", "ρ", "P(t0)", "尾界", "P/尾界", "核查"))
    rows = []
    for t0, extra in ((T0MIN, 0), (0.93, 1), (0.96, 1), (1.0, 1)):
        f = family(8, t0, extra=extra)
        c = check(f)
        tur = f["N"]*max(1.0 - THETA/t0**3, 0.0)
        ratio = c["P"]/tur if tur > 1e-6 else float("nan")
        ok = c["ok_edges"] and c["ok_sep"] and c["ok_dimer"]
        rows.append((f, c, tur, ratio))
        print("   %-8.4f %-7d %-6d %-6d %-10.3e %-10.3e %-7d %-9.1f %-9.5f %-7s" % (
            t0, f["N"], f["c0"], f["c2"], f["delta"], f["rho"], c["P"], tur, ratio,
            "OK" if ok else "FAIL"))
    print()
    print("   四条距离不等式的核查 (最小像距离; 应全部 >= 2t0, 二聚体 < 2t0):")
    for f, c, tur, ratio in rows:
        t0 = f["t0"]
        print("     t0=%.4f  代表-代表 min=%.6f (理论 d=%.6f)" % (t0, c["dmin_rep"], c["th_rep"]))
        if f["c2"] > 0:
            print("               卫星-代表 min=%.6f (理论 >= d-ρ=%.6f)  卫星-卫星 min=%.6f (理论 >= d-2ρ=%.6f)"
                  % (c["dmin_satrep"], c["th_satrep"], c["dmin_satsat"], c["th_satsat"]))
            print("               二聚体 max=%.3e (= ρ, < 2t0=%.4f)   非二聚体最小 = %.6f >= 2t0? %s"
                  % (c["dmax_dimer"], 2*t0, c["dmin_other"], c["ok_sep"]))
        print("               P(t0) = %d = c2 = %d? %s   (闭区间计数 %d; 对数 %d/%d/%d/%d = 代表/二聚体/卫星-代表/卫星-卫星)"
              % (c["P"], f["c2"], c["ok_edges"], c["Pclosed"], c["nrep"], c["ndim"], c["nsatrep"], c["nsatsat"]))
    print()
    print("   结论: P(t0) = c2 = N(1 - θ/(t0(1+δ))^3) 与尾界 N(1-θ/t0^3) 之比 -> 1 (δ->0),")
    print("   且 δ>0 时严格大于尾界. 故尾界在每个尺度上都是**下确界** (尖锐, 但不取到);")
    print("   t0 = θ^{1/3} 时由 fcc 晶体取到 (P = 0 = 尾界).")

    print()
    print("="*78)
    print("B. δ -> 0 扫描 (t0 = 1.0): 比值 P/尾界 - 1 ≈ 3θδ/(t0^3-θ) ∝ 1/c0 -> 0")
    print("   %-5s %-8s %-8s %-8s %-11s %-11s %-10s %-12s %-12s" % (
        "n", "c0", "N", "c2", "δ", "3θδ/(t0³-θ)", "P/尾界", "P/尾界-1", "理论"))
    for n in (6, 8, 12, 16, 20):
        f = family(n, 1.0, extra=1)
        c = check(f)
        tur = f["N"]*(1.0 - THETA)
        th = 3*THETA*f["delta"]/(1.0 - THETA)
        print("   %-5d %-8d %-8d %-8d %-11.3e %-11.3e %-10.6f %-12.3e %-12.3e %s" % (
            n, f["c0"], f["N"], f["c2"], f["delta"], th, c["P"]/tur, c["P"]/tur - 1.0, th,
            "OK" if (c["ok_edges"] and c["ok_sep"] and c["ok_dimer"]) else "FAIL"))
    print("   (δ ~ θ c2/(3 c0 t0^3) ~ 1/c0; 故 n -> ∞ 时比值 -> 1, 尾界是下确界)")

    print()
    print("="*78)
    print("C. 多尺度剖面: 同一个构型在所有尺度上的 P(t) vs 尾界 (LP 松弛只用 P >= 尾界)")
    print("   t0 = 0.96 (n=8): 二聚体在 h=ρ/2, 卫星-代表在 h>=t0(1+3δ/4), 代表-代表在 h>=t0(1+δ)")
    f = family(8, 0.96, extra=1)
    d0 = f["delta"]
    ts = np.array([T0MIN, 0.92, 0.94, 0.95, 0.955, 0.96, 0.96*(1 + 0.75*d0) + 1e-6,
                   0.96*(1 + d0) + 1e-6, 0.97, 0.98, 0.99, 1.0])
    P = profile(f, ts)
    print("   %-10s %-12s %-12s %-12s %-12s" % ("t", "P(t)", "P(t)/N", "尾界/N", "P/尾界"))
    for t, p in zip(ts, P):
        b = f["N"]*max(1.0 - THETA/t**3, 0.0)
        print("   %-10.6f %-12d %-12.5f %-12.5f %-12s" % (
            t, p, p/f["N"], b/f["N"], ("%.4f" % (p/b)) if b > 1e-6 else "尾界=0"))
    print("   对比: fcc 晶体 (t0=θ^{1/3}, 即低能构型) 的 P(t)/N = 6 对所有 t ∈ (θ^{1/3}, 1],")
    print("         而尾界/N <= 1-θ = %.5f —— 真实低能构型的 P 比尾界大 %.0f 倍." % (1 - THETA, 6/(1 - THETA)))
    print("   故 LP 松弛 (只约束 P >= 尾界) 是真正的松弛: 没有任何构型能在所有尺度上取到尾界,")
    print("   而能在**单一**尺度上逼近尾界的 ε-二聚体族在其它尺度上 P 远大于尾界.")

    print()
    print("="*78)
    print("D. 取到 (逼近) 尾界的构型不是低能构型: E/N 的严格下界")
    print("   F(h) >= (1-2h)^5/30 (h<=1/2)  [在 |z|<=1-r-2h 上 α_r(z)=α_r(z-a)=1]")
    print("   E/N >= (c2/N)·F(ρ/2) + (6c0/N)·F_cert(d/2)   (其余对 F>=0, 略去)")
    print("   %-8s %-8s %-10s %-12s %-12s %-12s %-10s %-10s" % (
        "t0", "c2/N", "h=ρ/2", "(1-2h)^5/30", "F_cert(d/2)", "E/N 下界", "/c_*", "/bcc"))
    for f, c, tur, ratio in rows:
        hn = f["d"]/2.0
        Fnn = L.F_cert(hn, 100, 0.003, 32, True, 16, True) if hn < 1.0 else 0.0
        E, Fd = energy_lb(f, Fnn)
        print("   %-8.4f %-8.4f %-10.2e %-12.5e %-12.5e %-12.5e %-10.0f %-10.2f" % (
            f["t0"], f["c2"]/f["N"], f["rho"]/2.0, Fd, Fnn, E, E/CSTAR, E/BCC_EC))
    print("   t0=1 时其余所有对 h>1 (F=0), 故 E/N = (c2/N)F(ρ/2) >= (1-θ)/30 = %.5e" % ((1 - THETA)/30))
    print("   = 当前双精度值 c_* = %.4e（未认证） 的 %.0f 倍, = bcc 晶体 E_Coul = %.3e 的 %.2f 倍."
          % (CSTAR, ((1 - THETA)/30)/CSTAR, BCC_EC, ((1 - THETA)/30)/BCC_EC))

    print()
    print("="*78)
    print("E. 辅助核实")
    f0 = F0(rmax=L.RMAX); f0full = F0(rmax=2.0)
    print("   F(0) 数值 (r 截到 RMAX=%.4f, 与 F_cert 同口径): %.6e" % (L.RMAX, f0))
    print("   F(0) 数值 (r 积分到 2, 完整):                    %.6e" % f0full)
    print("   严格下界 F(0) >= 1/30 = %.6e   (对比 F(θ^{1/3}) = 1.5257e-04, 比值 %.0f)"
          % (1.0/30, (1.0/30)/1.5257e-4))
    bad, worst, ng = check_pair_ineq()
    print("   逐点不等式 (Σα_i-1)^2 >= Σ_{i<j}(α_i+α_j-1)_+^2: 违反 %d 次 (随机 40 万 + 网格 %d 组), 最大超出 %.3e"
          % (bad, ng, worst))
    print()
    print("   总耗时 %.1f s" % (time.time() - T0))
