#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""diag_tail.py --- 尺度空间对角项恒等式 (eq:diag) 与 Φ(r) 的网格求值 (eq:Phi); 论文 Remark 7.5.

恒等式 (每个构型、每个 r, 代数恒等):
    D_r = ∫(n_r - 1)^2 dz = N (A_r - V_1) + 2 Σ_{i<j} C_r(2 h_ij),
    A_r = ∫ α_r^2 dz = C_r(0),   C_r(d) = (α_r * α_r)(d) = K_r(d)/V_r^2,
    K_r = 1_{B_1} * 1_{B_r} * 1_{B_1} * 1_{B_r}.
对角项 A_r - V_1 < 0, 必须由非对角项补偿. 用尾界 P(t) >= N(1 - θ t^{-3}) 下界非对角项后
    D_r/N >= Φ(r) := (A_r - V_1) + 6θ ∫_{θ^{1/3}}^{1+r} C_r(2t) t^{-4} dt      (eq:Phi)

**本脚本的结论 (否定, 论文 Remark 7.5).** Φ 只在 r < r_0 = 3.2851e-3 上为正, 且
    (1/2π) ∫_0^{r_0} r Φ(r) dr = 3.04e-9 = 3e-4 c_*,      c_* = 1.0304e-5,
比定理 J 的 c_* 小 3 个量级 => 对角项路线**无改进**. 把 D_r >= 0 作为 LP 松弛的附加约束
也**无改进**: 该约束可由 h >= 1 的对 (C_r(2t) > 0 但 F(t) = 0) 免费满足.

求值方法 (与论文 Reproducibility 一节一致): A_r 精确 (多项式被积函数, 40 点 Gauss-Legendre);
C_r(d) = E[L(|d - W|)], W = Z_1 + Z_2, Z_i 均匀于 B_r, L = 两单位球的透镜体积, 用 |W| 的径向
密度与闭式原函数 G(s) = ∫_0^s L(σ) σ dσ; t 与 s 方向用复合 Gauss-Legendre. 小 r 展开
(eq:Phiexp) 给出 Φ(0), I_2 与三个系数, 并与直接求积在 r = 3e-3 处比对.

注: 早期版本用较粗的均匀网格与右端点 Riemann 和, 给出 r_0 = 3.2729e-3 与 2.89e-9;
现版本与论文一致 (r_0 = 3.2851e-3, 3.04e-9).
"""
import numpy as np

pi = np.pi
THETA = pi/np.sqrt(18.0)
T0 = THETA**(1.0/3.0)
RMAX = 2.0**(1.0/3.0)
V1 = 4.0*pi/3.0
CSTAR = 1.030398e-05


def vcap(r1, r2, d):
    """两球交集体积 |B_{r1}(0) ∩ B_{r2}(d)|."""
    d = np.asarray(d, float)
    full = 4.0*pi/3.0*min(r1, r2)**3
    with np.errstate(divide="ignore", invalid="ignore"):
        part = pi*(r1 + r2 - d)**2*(d**2 + 2.0*d*(r1 + r2) - 3.0*(r1 - r2)**2)/(12.0*d)
    return np.where(d >= r1 + r2, 0.0, np.where(d <= abs(r1 - r2), full, part))


def Lvol(d):
    """L(d) = |B_1(0) ∩ B_1(d)| = (π/12)(2-d)^2(d+4), d < 2."""
    d = np.asarray(d, float)
    return np.where(d < 2.0, (pi/12.0)*(2.0 - d)**2*(d + 4.0), 0.0)


def G(sig):
    """G(σ) = ∫_0^σ L(s) s ds (闭式)."""
    sig = np.clip(sig, 0.0, 2.0)
    return (2.0*pi/3.0)*sig**2 - (pi/3.0)*sig**3 + (pi/60.0)*sig**5


def fw(s, r):
    """|W| 的径向密度, W = Z_1 + Z_2, Z_i 均匀于 B_r; 0 <= s <= 2r."""
    return (3.0*s*s/r**3)*(1.0 - 3.0*s/(4.0*r) + s**3/(16.0*r**3))


def Faux(t):
    return -(2.0/3.0)*t**-3 + 1.5*t**-2 + np.log(t)


PHI0 = 6.0*THETA*(2.0*pi/3.0)*(Faux(1.0) - Faux(T0))
C1 = -pi*36.0/35.0
I2 = (-1.0 + 0.25) - (-T0**-2 + 0.25*T0**-4)
C2 = 6.0*THETA*(pi/5.0)*I2
C3 = (pi/12.0)*(32.0/21.0)


def Phi_exp(r):
    """小 r 展开 (eq:Phiexp): Φ(r) = Φ(0) - (36π/35) r + (6πθ/5) I_2 r^2 + (8π/63) r^3."""
    return PHI0 + C1*r + C2*r*r + C3*r**3


_gx, _gw = np.polynomial.legendre.leggauss(40)


def A_r(r):
    """A_r = ∫α_r^2 = C_r(0) = E[L(|W|)] (多项式被积函数, 精确)."""
    hi = min(2.0*r, 2.0)
    s = 0.5*(_gx + 1.0)*hi
    w = 0.5*hi*_gw
    return float(np.sum(w*Lvol(s)*fw(s, r)))


def C_r(ds, r, npanel=1000, nnode=8, chunk=200):
    """C_r(d) = E[L(|d - W|)] 对一组 d > 0."""
    gx, gw = np.polynomial.legendre.leggauss(nnode)
    hi = 2.0*r
    edges = np.linspace(0.0, hi, npanel + 1)
    a = edges[:-1][:, None]
    b = edges[1:][:, None]
    s = (0.5*(gx + 1.0)[None, :]*(b - a) + a).ravel()
    w = (0.5*(b - a)*gw[None, :]).ravel()
    fs = fw(s, r)*w/(2.0*s)
    ds = np.atleast_1d(np.asarray(ds, float))
    out = np.empty(len(ds))
    for i in range(0, len(ds), chunk):
        dd = ds[i:i + chunk][:, None]
        dss = np.abs(dd - s[None, :])
        B = np.where(dss < 2.0, G(np.minimum(dd + s[None, :], 2.0)) - G(dss), 0.0)
        out[i:i + chunk] = np.sum(B*fs[None, :], axis=1)/ds[i:i + chunk]
    return out


def Phi(r, npanel_t=200, nnode_t=12):
    """Φ(r) = (A_r - V_1) + 6θ ∫_{θ^{1/3}}^{1+r} C_r(2t) t^{-4} dt  (eq:Phi, 复合 Gauss-Legendre)."""
    gx, gw = np.polynomial.legendre.leggauss(nnode_t)
    tmax = 1.0 + r
    edges = np.linspace(T0, tmax, npanel_t + 1)
    a = edges[:-1][:, None]
    b = edges[1:][:, None]
    t = (0.5*(gx + 1.0)[None, :]*(b - a) + a).ravel()
    w = (0.5*(b - a)*gw[None, :]).ravel()
    vals = C_r(2.0*t, r)
    return (A_r(r) - V1) + 6.0*THETA*float(np.sum(w*vals*t**-4))


if __name__ == "__main__":
    print("="*78)
    print("0. 恒等式核查")
    print("   ∫α_r dz = V_1 = %.6f (恒等, 数值):" % V1)
    for r in (0.05, 0.3, 1.0, RMAX):
        n = 8000
        rho = (np.arange(n) + 0.5)*(1.0 + r)/n
        f = vcap(r, 1.0, rho)
        val = float(np.sum(rho**2*f))*4.0*pi*(1.0 + r)/n/(4.0*pi*r**3/3.0)
        print("     r=%.4f  (1/V_r)∫ρ^2 f_r(ρ) 4π dρ = %.8f" % (r, val))
    print("   C_r(2h) 在 r->0 时趋于 V_lens(1,h) = (2π/3)(1-h)^2(2+h):")
    for h in (0.9047, 0.95, 0.99):
        print("     h=%.4f  C_0(2h) = %.8f   V_lens = %.8f" % (
            h, float(C_r([2.0*h], 1e-4)[0]), (2.0*pi/3.0)*(1.0 - h)**2*(2.0 + h)))

    print()
    print("="*78)
    print("1. 小 r 展开 (eq:Phiexp)")
    print("   Φ(0) = 6θ ∫_{θ^{1/3}}^{1} V_lens(1,t) t^{-4} dt = %.10f" % PHI0)
    print("   I_2  = ∫_{θ^{1/3}}^{1} (2t - 1/t) t^{-4} dt      = %.10f" % I2)
    print("   系数: -(36π/35) = %.10f,  (6πθ/5) I_2 = %.10f,  8π/63 = %.10f" % (C1, C2, C3))

    print()
    print("="*78)
    print("2. Φ(r) 在论文引用的八个 r 上 (直接求积 eq:Phi)")
    vals8 = {}
    for r in (1e-4, 1e-3, 3e-3, 1e-2, 0.1, 0.3, 1.0, RMAX):
        vals8[r] = Phi(r)
        print("   r=%-10.6g Φ=%+.6e" % (r, vals8[r]))

    print()
    print("="*78)
    print("3. 零点 r_0, (1/2π)∫_0^{r_0} r Φ(r) dr, 以及展开与求积的吻合")
    roots = np.roots([C3, C2, C1, PHI0])
    r0 = min(float(x.real) for x in roots if abs(x.imag) < 1e-12 and x.real > 0)
    print("   r_0 (三次展开的根) = %.6e" % r0)
    I_closed = (PHI0*r0**2/2.0 + C1*r0**3/3.0 + C2*r0**4/4.0 + C3*r0**5/5.0)/(2.0*pi)
    gx, gw = np.polynomial.legendre.leggauss(12)
    t = 0.5*(gx + 1.0)*r0
    w = 0.5*r0*gw
    I_num = float(np.sum(w*t*np.array([Phi(x) for x in t])))/(2.0*pi)
    print("   (1/2π)∫_0^{r_0} r Φ dr, 展开闭式 = %.6e" % I_closed)
    print("   (1/2π)∫_0^{r_0} r Φ dr, 直接求积 = %.6e" % I_num)
    print("   = 定理 J 的 c_* = %.4e 的 %.4e 倍  =>  对角项路线**无改进**" % (CSTAR, I_closed/CSTAR))
    print("   |Φ(3e-3) 求积 - Φ(3e-3) 展开| = %.3e" % abs(vals8[3e-3] - Phi_exp(3e-3)))

    print()
    print("="*78)
    print("4. 为什么 LP 松弛 (加 D_r>=0 的约束) 也无改进")
    print("   约束 (B): ∫C_r(2t) dP(t) >= N (V_1 - A_r)/2.  用 h>=1 的对 (F=0) 满足它所需的对数/粒子:")
    print("   %-9s %-14s %-14s %-16s %-14s" % ("r", "V_1-A_r", "C_r(2)", "需 (V_1-A_r)/(2C_r(2))", "尾界给的 P/N"))
    for r in (0.1, 0.3, 0.6, 1.0, RMAX):
        gam = (V1 - A_r(r))/2.0
        c2 = float(C_r([2.0], r)[0])
        print("   %-9.4f %-14.6e %-14.6e %-16.4f %-14.4f" % (r, 2.0*gam, c2, gam/c2, 1.0 - THETA))
    print("   可用的 h>=1 的对数/粒子 = (N-1)/2 - P(1)/N >= (N-1)/2 - (1-θ) ~ N/2 -> ∞,")
    print("   故约束 (B) 总能被 h>=1 的对免费满足 (它们对 ∫F dP 的贡献为 0).")
    print("   => LP 松弛 (尾界 + D_r>=0) 的最优值 = 只用尾界的最优值 = ∫F dB/N, **无改进**.")
    print()
    print("   真正的堵点: 约束 (B) 要求 O(1) 对/粒子 (晶体: 6 对/粒子, h=θ^{1/3}),")
    print("   而尾界只给 (1-θ t^{-3}) <= 0.26 对/粒子 —— 差 %.0f 倍, 正是结晶型困难." % (6.0/(1.0 - THETA)))
