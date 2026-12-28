#!/usr/bin/env python3
"""
voronoi_bridge.py --- Voronoi 胞体积桥 + 浴缸原理的联合界 (严格分析)

记号: 点集 {x_i}, 周期盒 |Λ| = N V_1 (V_1 = 4π/3), Voronoi 胞 V_i,
      h_i = ½ min_{j≠i}|x_i-x_j| (内切半径), R_i = max_{y∈V_i}|y-x_i| (外接半径),
      β_i = (|V_i|/V_1)^{1/3},  G = {y : n(y) = 0} (未覆盖区).
      定理 S: E_Coul = (1/2π)∫_0^∞ r [D_r + D_r^-] dr, D_r = ∫(n_r-1)_+^2, D_r^- = ∫(1-n_r)_+^2.

V1 (严格).  V_i \ B_1(x_i) ⊂ G.  证明: y∈V_i 且 |y-x_i|>1 ⇒ |y-x_j| ≥ |y-x_i| > 1 (∀j).
V2 (严格, Jensen/浴缸).  ∫_{V_i \ B_1(x_i)} (|y-x_i|-1)^2 dy ≥ 4π Φ(β_i),
      Φ(β) = β^5/5 - β^4/2 + β^3/3 - 1/30 (β≥1),  0 (β≤1).
      证明: 胞凸且含 x_i, 径向函数 ρ(u) 给出 |V_i| = (1/3)∫ρ^3 dω, 左端 = ∫Φ(ρ(u))dω.
            g(q) := Φ(q^{1/3}) 满足 g'(q) = (q^{1/3}-1)^2/3, g''(q) = 2(q^{1/3}-1)/(9 q^{2/3}) ≥ 0
            (q≥0, 在 q=1 处 C^1), 故 Jensen: ∫Φ(ρ)dω/4π ≥ Φ((∫ρ^3 dω/4π)^{1/3}) = Φ(β).
V3 (严格).  D_r^- ≥ |G_r| (在 G_r 上 n_r=0) ⇒ E_gap ≥ (1/4π)∫_G (d(y,X)-1)^2 dy ≥ Σ_i Φ(β_i).
      (深洞引理: 深洞深度 δ 单独贡献 ≥ δ^5/30.)
V4 (严格).  联合界  E ≥ max(c_*^{Turán} N, ½ Σ_i F(β_i)) + Σ_i Φ(β_i).
      下确界 = c_*^{Turán} N: 取 β_i ≡ 1 (bcc 晶格即如此) 时两项同时为 0.
      ⇒ 胞体积桥 + 浴缸不给任何无条件改进.
V5.  "平均内切球界" (1/N)Σ h_i^3 ≤ θ 在二维被 4.8.8 铺砌反驳 (0.9201 > π/√12 = 0.9069).
"""
import numpy as np

V1 = 4*np.pi/3
TH = np.pi/np.sqrt(18.0)


def Phi(beta):
    b = np.asarray(beta, float)
    return np.where(b >= 1.0, b**5/5 - b**4/2 + b**3/3 - 1.0/30.0, 0.0)


def fib_sphere(n):
    k = np.arange(n) + 0.5
    z = 1 - 2*k/n
    r = np.sqrt(np.maximum(1 - z*z, 0.0))
    ph = np.pi*(1 + 5**0.5)*k
    return np.stack([r*np.cos(ph), r*np.sin(ph), z], 1)


def lattice_points(kind, a, R=3.4):
    if kind == "sc":
        basis = np.array([[0.0, 0.0, 0.0]])
    elif kind == "bcc":
        basis = np.array([[0.0, 0.0, 0.0], [0.5, 0.5, 0.5]])
    elif kind == "fcc":
        basis = np.array([[0.0, 0.0, 0.0], [0.0, 0.5, 0.5], [0.5, 0.0, 0.5], [0.5, 0.5, 0.0]])
    basis = basis*a
    n = int(np.ceil(R/a)) + 1
    pts = []
    for i in range(-n, n+1):
        for j in range(-n, n+1):
            for k in range(-n, n+1):
                for b in basis:
                    p = np.array([i, j, k], float)*a + b
                    if 1e-9 < np.linalg.norm(p) < R:
                        pts.append(p)
    return np.array(pts)


def radial(pts, dirs, tmax=3.2, it=46):
    """胞的径向函数 ρ(u): tu ∈ V_0  <=>  min_s (|s|^2 - 2t(u·s)) ≥ 0  (关于 t 线性 ⇒ 二分)"""
    us = dirs @ pts.T
    s2 = (pts**2).sum(1)
    lo = np.zeros(len(dirs)); hi = np.full(len(dirs), tmax)
    for _ in range(it):
        mid = 0.5*(lo + hi)
        g = (s2[None, :] - 2*mid[:, None]*us).min(1)
        ok = g >= 0
        lo = np.where(ok, mid, lo); hi = np.where(ok, hi, mid)
    return lo


def analyse(kind, nu=8000, a=None):
    if a is None:
        a = {"sc": V1**(1/3), "bcc": (2*V1)**(1/3), "fcc": (4*V1)**(1/3)}[kind]
    pts = lattice_points(kind, a)
    dirs = fib_sphere(nu)
    rho = radial(pts, dirs)
    dA = 4*np.pi/nu
    vol = np.sum(rho**3)*dA/3.0
    beta = (vol/V1)**(1/3)
    lhs = float(np.sum(Phi(rho))*dA)          # ∫_{S^2} Φ(ρ(u)) dω  = 真实的胞内间隙侧积分
    rhs = float(4*np.pi*Phi(beta))            # V2 的下界
    h0 = 0.5*np.min(np.linalg.norm(pts, axis=1))
    # V1 检验: 胞内球外的点, 最近格点是否就是原点 (⇒ d(y,X)=|y|>1 ⇒ n(y)=0)
    tt = np.linspace(1.0, 1.0, 1)             # 占位, 下面逐方向取样
    worst = -np.inf; cnt = 0
    for frac in (0.02, 0.3, 0.6, 0.98):
        t = 1.0 + frac*(rho - 1.0)
        m = rho > 1.0 + 1e-6
        y = dirs[m]*t[m][:, None]
        dmin = np.min(np.linalg.norm(y[:, None, :] - pts[None, :, :], axis=2), axis=1)
        worst = max(worst, float(np.max(t[m] - dmin)))   # 原点须是最近格点 ⇒ 应 <= 0
        cnt += int(m.sum())
    return dict(kind=kind, a=a, vol=vol, beta=beta, h0=h0, R0=float(rho.max()),
                lhs=lhs, rhs=rhs, Egap_true=lhs/(4*np.pi), Egap_bnd=float(Phi(beta)),
                v1_cnt=cnt, v1_err=worst, deephole=(float(rho.max())-1.0)**5/30.0)


print("="*78)
print("A. 引理 V1 (胞内球外 ⊂ 未覆盖区) 与 V2 (Jensen/浴缸下界) 的晶格检验")
print("   V2: ∫_{V_i\B_1}(|y-x_i|-1)^2 dy = ∫_{S^2}Φ(ρ(u))dω  ≥  4πΦ(β_i)")
hdr = "%-4s %8s %8s %8s %8s %11s %11s %11s %11s" % (
    "lat", "β", "h_0", "R_0", "R_0-1", "LHS(真实)", "RHS(V2)", "E_gap真实", "E_gap界")
print(hdr)
res = {}
for kind in ("sc", "bcc", "fcc"):
    r = analyse(kind); res[kind] = r
    print("%-4s %8.5f %8.5f %8.5f %8.5f %11.3e %11.3e %11.3e %11.3e" % (
        kind, r["beta"], r["h0"], r["R0"], r["R0"]-1.0, r["lhs"], r["rhs"],
        r["Egap_true"], r["Egap_bnd"]))
    print("     V1: %d 个胞内球外取样点, max[|y| - d(y,X\\{x_i})] = %+.2e (应 < 0: 原点严格最近)" % (r["v1_cnt"], r["v1_err"]))
print("   注: 三个晶格的 β 都恰为 1 (胞体积 = V_1), 故 V2/V3 的体积界给 0, 而真实的间隙侧积分为正:")
print("       bcc  E_gap(真实, 每胞) = %.3e,  体积界 Φ(1) = %.3e,  深洞引理 δ^5/30 = %.3e" % (
    res["bcc"]["Egap_true"], res["bcc"]["Egap_bnd"], res["bcc"]["deephole"]))
print()
print("   非平凡 Jensen 检验 (β ≠ 1): 把 sc 晶格常数缩放, 使胞体积为 c·V_1")
print("   %-8s %9s %9s %12s %12s %8s" % ("c", "β", "R_0", "LHS(真实)", "RHS(V2)", "LHS/RHS"))
for cscale in (0.5, 0.8, 1.25, 2.0, 4.0):
    rr = analyse("sc", a=(cscale*V1)**(1/3))
    print("   %-8.2f %9.5f %9.5f %12.4e %12.4e %8s" % (
        cscale, rr["beta"], rr["R0"], rr["lhs"], rr["rhs"],
        ("%.3f" % (rr["lhs"]/rr["rhs"])) if rr["rhs"] > 1e-12 else "inf"))
print("       ⇒ 能量藏在胞的**形状**里 (bcc 截角八面体的顶点 R_0=%.4f), 体积量看不见." % res["bcc"]["R0"])

print()
print("="*78)
print("B. 引理 V4: 联合界的下确界 (浴缸原理)")
print("   E ≥ max(c_*^{Turán} N, ½Σ F(β_i)) + ΣΦ(β_i),  约束 Σβ_i^3 = N")
print("   Φ(1) = %.3e,  F(1) = 0  ⇒  取 β_i≡1 得联合界 = c_*^{Turán} N (无改进)" % float(Phi(1.0)))
print("   Φ 在 β>1 单调增 (Φ'(β)=(β-1)^2 β^2), β<1 为 0 ⇒ 偏离 β=1 只会抬高界")
for b in (0.9, 1.0, 1.05, 1.1, 1.2, 1.4):
    print("     β=%.2f: Φ(β) = %.4e" % (b, float(Phi(b))))
print("   结论: 下确界在 β_i≡1 取得, 且 bcc 晶格实现该情形 ⇒ 胞体积桥 + 浴缸 = 现有界, 无条件改进为 0.")

print()
print("="*78)
print("C. V5: 平均内切球界 (1/N)Σh_i^3 ≤ θ 的二维反例 (4.8.8 截角正方形铺砌, 是退化 Voronoi 图)")
a2 = 1.0
Aoct = 2*(1+np.sqrt(2))*a2**2; roct = a2*(1+np.sqrt(2))/2
Ains_oct = np.pi*roct**2; Ains_sq = np.pi*(a2/2)**2
Asq = a2**2
dens_oct = Ains_oct/Aoct; dens_sq = Ains_sq/Asq
avg = (Ains_oct + Ains_sq)/(Aoct + Asq)
th2 = np.pi/np.sqrt(12.0)
print("   正八边形: 面积 %.4f, 内切圆面积 %.4f, 内切密度 %.4f" % (Aoct, Ains_oct, dens_oct))
print("   正方形  : 面积 %.4f, 内切圆面积 %.4f, 内切密度 %.4f" % (Asq, Ains_sq, dens_sq))
print("   每个八边形配一个正方形: 面积加权内切密度 = %.4f" % avg)
print("   θ_2D = π/√12 = %.4f   ⇒  平均内切密度 %.4f > θ_2D, 反例成立" % (th2, avg))
print("   三维晶格的实际值: sc %.4f, bcc %.4f, fcc %.4f (= θ_3D = %.4f)" % (
    res["sc"]["h0"]**3, res["bcc"]["h0"]**3, res["fcc"]["h0"]**3, TH))
print("   ⇒ 不存在 '用内切球平均密度' 替代覆盖亏损的路子 (二维已反驳).")
