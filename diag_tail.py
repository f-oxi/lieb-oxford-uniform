#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""diag_tail.py --- 尺度空间对角项恒等式 + 尾界: **方向排除** (量化)

恒等式 (每个构型、每个 r, 代数恒等):
    D_r = ∫(n_r - 1)^2 dz = N (A_r - V_1) + 2 Σ_{i<j} C_r(2 h_ij),
    A_r = ∫ α_r^2 dz = C_r(0),   C_r(d) = (α_r * α_r)(d) = K_r(d)/V_r^2,
    K_r = 1_{B_1}*1_{B_r}*1_{B_1}*1_{B_r}   (next_steps.md 8 / open_problems.md 2 未试方向第 2 条).
对角项 A_r - V_1 < 0, 必须由非对角项补偿.

**本脚本的结论 (否定).** 非对角项用尾界 P(t) >= N(1-θ t^{-3}) 严格下界后
    D_r/N >= Φ(r) := (A_r - V_1) + 6θ ∫_{θ^{1/3}}^{1+r} C_r(2t) t^{-4} dt
在 r > r_0 ≈ 3e-3 上**全为负**, 故 (1/2π)∫ r max(Φ,0) dr ~ 1e-9, 比定理 J 的 c_* = 1.03e-5 小 3 个量级.
把 D_r >= 0 (即 Φ 的约束) 作为 LP 松弛的附加约束也**无改进**: 该约束可由 h >= 1 的对
(C_r(2t) > 0 但 F(t) = 0) 免费满足. 故对角项路线需要比尾界强 ~20 倍的非对角下界
(= 结晶型困难), 与文档的判断一致, 现已量化.
"""
import numpy as np
import ln_overlap5 as L

V1 = 4*np.pi/3
THETA = np.pi/np.sqrt(18.0)
T0 = THETA**(1.0/3.0)
RMAX = 2.0**(1.0/3.0)
CSTAR = 1.030398e-5


def fr(r, rho):
    """f_r(ρ) = |B_r(0) ∩ B_1(ρ)|"""
    return L.Vcap(r, 1.0, rho)


def A_r(r, nrho=8000):
    R = 1.0 + r
    rho = (np.arange(nrho) + 0.5)*R/nrho
    f = fr(r, rho)
    return 4*np.pi*float(np.sum(rho**2*f*f))*R/nrho/(4*np.pi*r**3/3)**2


def C_r(r, d, nrho=4000):
    """C_r(d) = (α_r*α_r)(d) = (2π/(d V_r^2)) ∫ ρ f_r(ρ) [G(ρ+d) - G(|ρ-d|)] dρ, G(x)=∫_0^x s f_r(s)ds."""
    R = 1.0 + r
    rho = (np.arange(nrho) + 0.5)*R/nrho
    f = fr(r, rho)
    s = np.linspace(0.0, R, nrho + 1)
    fs = fr(r, 0.5*(s[:-1] + s[1:]))
    G = np.concatenate([[0.0], np.cumsum(0.5*(s[1:]**2 - s[:-1]**2)*fs)])
    inner = np.interp(np.clip(rho + d, 0, R), s, G) - np.interp(np.clip(np.abs(rho - d), 0, R), s, G)
    return 2*np.pi/(d*(4*np.pi*r**3/3)**2)*float(np.sum(rho*f*inner))*R/nrho


def Phi(r, nt=400, nrho=4000, ret_parts=False):
    """Φ(r) = (A_r - V_1) + 6θ ∫_{T0}^{1+r} C_r(2t) t^{-4} dt (下 Riemann 和, 严格)."""
    ts = np.linspace(T0, 1.0 + r, nt + 1)
    C = np.array([C_r(r, 2*t, nrho) for t in ts])
    lo = float(np.sum(C[1:]*(ts[:-1]**(-3) - ts[1:]**(-3))))/3.0
    a = A_r(r, 4*nrho)
    if ret_parts:
        return (a - V1) + 6*THETA*lo, a - V1, 6*THETA*lo
    return (a - V1) + 6*THETA*lo


if __name__ == "__main__":
    print("="*78)
    print("0. 恒等式核查")
    print("   ∫α_r dz = V_1 = %.6f (恒等, 数值):" % V1)
    for r in (0.05, 0.3, 1.0, RMAX):
        rho = (np.arange(8000) + 0.5)*(1 + r)/8000
        print("     r=%.4f  (4π/V_r)∫ρ^2 f_r dρ = %.8f" % (
            r, 4*np.pi*float(np.sum(rho**2*fr(r, rho)))*(1 + r)/8000/(4*np.pi*r**3/3)))
    print("   C_r(2h) 在 r->0 时趋于 V_lens(1,h) = (2π/3)(1-h)^2(2+h):")
    for h in (0.9047, 0.95, 0.99):
        print("     h=%.4f  C_0(2h) = %.8f   V_lens = %.8f" % (h, C_r(1e-4, 2*h), (2*np.pi/3)*(1-h)**2*(2+h)))

    print()
    print("="*78)
    print("1. Φ(r) = (A_r - V_1) + 6θ ∫ C_r(2t) t^{-4} dt")
    print("   %-9s %-14s %-14s %-14s %-14s" % ("r", "A_r - V_1", "6θ∫C_r t^-4", "Φ(r)", "补偿/对角项"))
    for r in (1e-4, 0.001, 0.002, 0.003, 0.005, 0.01, 0.02, 0.05, 0.1, 0.3, 0.6, 1.0, RMAX):
        p, a, b = Phi(r, ret_parts=True)
        print("   %-9.4f %-14.6e %-14.6e %-14.6e %-14.4f" % (r, a, b, p, b/(-a)))

    print()
    print("="*78)
    print("2. Φ 的零点 r_0 与 (1/2π)∫_0^{r_0} r Φ(r) dr")
    lo, hi = 1e-4, 0.02
    for _ in range(40):
        mid = 0.5*(lo + hi)
        if Phi(mid) > 0: lo = mid
        else: hi = mid
    r0 = 0.5*(lo + hi)
    print("   r_0 = %.6e   (Φ(r_0) = %.3e)" % (r0, Phi(r0)))
    rg = np.linspace(0.0, r0, 41)
    PG = np.array([Phi(max(x, 1e-5)) for x in rg[1:]])
    c0 = float(np.sum(PG*(rg[1:]**2 - rg[:-1]**2)/2.0))/(2*np.pi)
    print("   (1/2π)∫_0^{r_0} r Φ(r) dr (右端点, 严格) = %.4e" % c0)
    print("   = 定理 J 的 c_* = %.4e 的 %.4f 倍  =>  对角项路线**无改进**" % (CSTAR, c0/CSTAR))

    print()
    print("="*78)
    print("3. 为什么 LP 松弛 (加 D_r>=0 的约束) 也无改进")
    print("   约束 (B): ∫C_r(2t) dP(t) >= N (V_1 - A_r)/2.  用 h>=1 的对 (F=0) 满足它所需的对数/粒子:")
    print("   %-9s %-14s %-14s %-16s %-14s" % ("r", "V_1-A_r", "C_r(2)", "需 (V_1-A_r)/(2C_r(2))", "尾界给的 P/N"))
    for r in (0.1, 0.3, 0.6, 1.0, RMAX):
        gam = (V1 - A_r(r))/2.0
        c2 = C_r(r, 2.0)
        need = gam/c2
        print("   %-9.4f %-14.6e %-14.6e %-16.4f %-14.4f" % (r, 2*gam, c2, need, 1 - THETA))
    print("   可用的 h>=1 的对数/粒子 = (N-1)/2 - P(1)/N >= (N-1)/2 - (1-θ) ~ N/2 -> ∞,")
    print("   故约束 (B) 总能被 h>=1 的对免费满足 (它们对 ∫F dP 的贡献为 0).")
    print("   => LP 松弛 (尾界 + D_r>=0) 的最优值 = 只用尾界的最优值 = ∫F dB/N, **无改进**.")
    print()
    print("   真正的堵点: 约束 (B) 要求 O(1) 对/粒子 (晶体: 6 对/粒子, h=θ^{1/3}),")
    print("   而尾界只给 (1-θ t^{-3}) <= 0.26 对/粒子 —— 差 %.0f 倍, 正是结晶型困难." % (6/(1 - THETA)))
