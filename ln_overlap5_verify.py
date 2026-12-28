#!/usr/bin/env python3
"""
ln_overlap5_verify.py --- 定理 J 的独立核实 (逐点/逐格/逐边界胞)

A. 闭式 I(r,ρ) = ∫_0^r Vcap(s,1,ρ)/s^2 ds 与 ᾱ(ρ) vs 数值积分
B. (J1) r-方向 Jensen: 细网格 r-积分 vs ((r1^2-r0^2)/2) f(ᾱ1,ᾱ2)
C. (J2) ρ-方向 Jensen: 细网格胞积分 vs e^2[m ρ1cρ2c + (f_avg-m) ρ1loρ2lo]
D. (J2') 边界胞子格: 细网格 (只计 D_h 内) vs Σ_{子格 ⊂ D_h} m_S ρ1c ρ2c (e/Mb)^2
E. F_cert 关于 h 递减 (t-积分取右端点需要) 与 nbins/e/Mb 收敛
"""
import numpy as np
import ln_overlap5 as L

H0 = (np.pi/np.sqrt(18))**(1.0/3.0)
f2 = L.f2


def cell_bound(r0, r1, i, j, C):
    """(J2) 严格界 vs 细网格数值积分 (胞 i,j 须完全在 D_h 内)"""
    e = C.e; lo1 = C.lo[i]; lo2 = C.lo[j]
    N, A = C.abar(r0, r1)
    m = float(max(N[i+1] + N[j+1] - 1.0, 0.0)**2)
    favg = float(max(A[i] + A[j] - 1.0, 0.0)**2)
    c1 = lo1 + 0.5*e; c2 = lo2 + 0.5*e
    bnd = e*e*(m*c1*c2 + (favg - m)*lo1*lo2)
    n = 300
    g1 = lo1 + (np.arange(n) + 0.5)*e/n; g2 = lo2 + (np.arange(n) + 0.5)*e/n
    G1, G2 = np.meshgrid(g1, g2, indexing="ij")
    val = f2(L.alpha_bar(r0, r1, G1), L.alpha_bar(r0, r1, G2))
    num = float(np.sum(G1*G2*val)*(e/n)**2)
    return bnd, num


def bnd_bound(r0, r1, k, C):
    """(J2') 边界胞 k 的严格界 vs 细网格数值积分 (只计落在 D_h 内的部分)"""
    i, j = int(C.bi[k]), int(C.bj[k]); e = C.e
    Sb = L.alpha_bar(r0, r1, C.subb)
    msub = f2(Sb[i][:, None], Sb[j][None, :])
    bnd = float(np.sum(C.wsub[k]*msub))
    n = 300
    g1 = C.lo[i] + (np.arange(n) + 0.5)*e/n; g2 = C.lo[j] + (np.arange(n) + 0.5)*e/n
    G1, G2 = np.meshgrid(g1, g2, indexing="ij")
    inside = L.inD(G1, G2, C.h)
    val = f2(L.alpha_bar(r0, r1, G1), L.alpha_bar(r0, r1, G2))
    num = float(np.sum(G1*G2*val*inside)*(e/n)**2)
    return bnd, num


print("="*78)
print("A. 闭式 I(r,ρ) 与 ᾱ(ρ) vs 数值积分")
worst = 0.0
for (r, rho) in ((0.3, 0.9), (0.5, 1.1), (1.0, 1.2), (1.2, 0.7), (0.05, 0.95), (1.25, 2.2),
                 (0.8, 0.3), (1.1, 1.0), (2.0, 0.5), (0.0126, 0.999), (0.0126, 1.001)):
    a = float(L.Ifun(r, rho)); b = L.I_num(r, rho)
    worst = max(worst, abs(a - b)/max(abs(b), 1e-12))
print("   11 组 (r,ρ) 的 I: 最大相对偏差 = %.2e" % worst)
worst = 0.0
for (r0, r1, rho) in ((0.0, 0.0126, 0.9), (0.0, 0.0126, 1.05), (0.3, 0.3126, 0.8),
                      (0.9, 0.9126, 1.15), (0.0, 1.2599, 0.5), (0.0, 1.2599, 1.5),
                      (0.6, 0.6126, 0.99), (1.2, 1.2599, 2.1), (0.0, 0.0126, 0.9999)):
    a = float(L.alpha_bar(r0, r1, rho)); b = L.abar_num(r0, r1, rho)
    worst = max(worst, abs(a - b)/max(abs(b), 1e-12))
print("   9 组 (bin,ρ) 的 ᾱ: 最大相对偏差 = %.2e" % worst)

print()
print("="*78)
print("B. (J1) r-方向 Jensen 逐点核实")
rng = np.random.default_rng(11)
ratios = []; nbad = 0; ntot = 0
for _ in range(2000):
    r0 = float(rng.random()*1.2); r1 = min(r0 + 0.006 + 0.03*rng.random(), L.RMAX)
    if r1 - r0 < 1e-6: continue
    p1 = 0.4 + 1.0*rng.random(); p2 = 0.4 + 1.0*rng.random()
    s = np.linspace(r0, r1, 2001); sm = 0.5*(s[:-1] + s[1:])
    num = float(np.sum(sm*f2(L.alpha_r(sm, p1), L.alpha_r(sm, p2)))*(r1 - r0)/2000)
    jb = ((r1**2 - r0**2)/2)*float(f2(L.alpha_bar(r0, r1, p1), L.alpha_bar(r0, r1, p2)))
    ntot += 1
    if jb > num*(1 + 1e-9) + 1e-15: nbad += 1
    if num > 1e-12: ratios.append(jb/num)
ratios = np.array(ratios)
print("   %d 组随机 (bin, ρ1, ρ2), 其中 %d 组非平凡 (数值积分 > 1e-12)" % (ntot, len(ratios)))
print("   Jensen 界 > 数值积分 的次数 = %d (应 0)" % nbad)
print("   界/数值: min = %.6f, 中位数 = %.6f, max = %.6f  (应 <= 1)" % (
    ratios.min(), float(np.median(ratios)), ratios.max()))

print()
print("="*78)
print("C. (J2) ρ-方向 Jensen 逐格核实 (h = %.6f, e = 0.003, M = 32)" % H0)
C = L.get_cell(H0, 0.003, 32, 16)
ii, jj = np.nonzero(C.ok)
pick = rng.choice(len(ii), size=200, replace=False)
rs = np.linspace(0.0, L.RMAX, 101)
ncell = 0; nbad = 0; rmin = 1e9; rsum = 0.0; nact = 0
for k in pick:
    i, j = int(ii[k]), int(jj[k])
    for b in rng.choice(100, size=2, replace=False):
        r0, r1 = rs[b], rs[b+1]
        bnd, num = cell_bound(r0, r1, i, j, C)
        ncell += 1
        if bnd > num*(1 + 1e-8) + 1e-18: nbad += 1
        if num > 1e-14:
            nact += 1; rmin = min(rmin, bnd/num); rsum += bnd/num
print("   %d 个 (胞, bin) 组合: 界 > 数值 的次数 = %d (应 0)" % (ncell, nbad))
print("   其中 %d 个非平凡; 界/数值: min = %.6f, 均值 = %.6f  (应 <= 1)" % (
    nact, rmin, rsum/max(nact, 1)))

print()
print("="*78)
print("D. (J2') 边界胞子格核实 (Mb = 16)")
nb = len(C.bi)
pick = rng.choice(nb, size=min(300, nb), replace=False)
ncell = 0; nbad = 0; rmin = 1e9; rsum = 0.0; nact = 0
for k in pick:
    for b in rng.choice(100, size=3, replace=False):
        r0, r1 = rs[b], rs[b+1]
        bnd, num = bnd_bound(r0, r1, int(k), C)
        ncell += 1
        if bnd > num*(1 + 1e-8) + 1e-18: nbad += 1
        if num > 1e-14:
            nact += 1; rmin = min(rmin, bnd/num); rsum += bnd/num
print("   %d 个 (边界胞, bin) 组合: 界 > 数值 的次数 = %d (应 0)" % (ncell, nbad))
print("   其中 %d 个非平凡; 界/数值: min = %.6f, 均值 = %.6f  (应 <= 1)" % (
    nact, rmin, rsum/max(nact, 1)))
print("   注: 界只计完全落在 D_h 内的子格, 故必然 <= 数值 (数值含跨界子格的部分贡献)")

print()
print("="*78)
print("E. F_cert 关于 h 递减? (t-积分取右端点需要)")
print("   理论: f_r(z)=α_r(|z|) 径向递减 => Ψ(r,h)=const+2(f_r*f_r)(2h), 卷积仍径向递减")
hs = np.array([H0, 0.92, 0.94, 0.96, 0.98, 0.995])
vals = np.array([L.F_cert(x, 100, 0.003, 32, True, 16, True) for x in hs])
print("   " + "  ".join("h=%.4f:%.4e" % (x, v) for x, v in zip(hs, vals)))
print("   递减?", bool(np.all(np.diff(vals) < 0)))
