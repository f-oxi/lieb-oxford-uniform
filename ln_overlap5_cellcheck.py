#!/usr/bin/env python3
"""
ln_overlap5_cellcheck.py --- (J2) 逐格界的**紧度**检查 (只看被积函数显著非零的胞)

verify 脚本的 C 段从整个 ok 掩码里随机取胞, 绝大多数落在被积函数为 0 的区域,
所以"非平凡样本"多是 m ~ 1e-14 的退化胞, 相对损失被放大. 这里改为只取 m > 1e-3 的胞,
并按贡献加权统计 界/数值.
"""
import numpy as np
import ln_overlap5 as L

H0 = (np.pi/np.sqrt(18))**(1.0/3.0)
C = L.get_cell(H0, 0.003, 32, 16)
f2 = L.f2
rng = np.random.default_rng(5)
rs = np.linspace(0.0, L.RMAX, 101)
e = C.e
rows = []
for b in range(0, 100, 4):
    r0, r1 = rs[b], rs[b+1]
    N, A = C.abar(r0, r1)
    mlow = f2(N[1:, None], N[None, 1:])
    sig = np.nonzero(mlow > 1e-3)
    if len(sig[0]) == 0: continue
    pick = rng.choice(len(sig[0]), size=min(25, len(sig[0])), replace=False)
    for k in pick:
        i, j = int(sig[0][k]), int(sig[1][k])
        lo1 = C.lo[i]; lo2 = C.lo[j]
        m = float(mlow[i, j]); favg = float(f2(A[i], A[j]))
        bnd = e*e*(m*(lo1 + 0.5*e)*(lo2 + 0.5*e) + (favg - m)*lo1*lo2)
        n = 300
        g1 = lo1 + (np.arange(n) + 0.5)*e/n; g2 = lo2 + (np.arange(n) + 0.5)*e/n
        G1, G2 = np.meshgrid(g1, g2, indexing="ij")
        val = f2(L.alpha_bar(r0, r1, G1), L.alpha_bar(r0, r1, G2))
        num = float(np.sum(G1*G2*val)*(e/n)**2)
        rows.append((bnd, num, m, lo1, lo2))
rows = np.array(rows)
nbad = int(np.sum(rows[:, 0] > rows[:, 1]*(1 + 1e-8) + 1e-18))
rat = rows[:, 0]/np.maximum(rows[:, 1], 1e-300)
wt = rows[:, 1]/rows[:, 1].sum()
print("="*78)
print("(J2) 逐格界紧度 (只取 m > 1e-3 的胞; h = %.6f, e = %.4f, M = 32)" % (H0, e))
print("   样本数 = %d, 界 > 数值 的次数 = %d (应 0)" % (len(rows), nbad))
print("   界/数值: min = %.6f, 5%% 分位 = %.6f, 中位数 = %.6f, max = %.6f"
      % (rat.min(), float(np.percentile(rat, 5)), float(np.median(rat)), rat.max()))
print("   按贡献加权的平均 界/数值 = %.6f" % float(np.sum(wt*rat)))
print("   按贡献加权的总损失 = %.3e" % float(np.sum(wt*(1 - rat))))
print()
print("   分层 (按角点值 m):")
for lo_m, hi_m in ((1e-3, 1e-2), (1e-2, 1e-1), (1e-1, 1.0)):
    sel = (rows[:, 2] >= lo_m) & (rows[:, 2] < hi_m)
    if sel.sum() == 0: continue
    w2 = rows[sel, 1]/rows[sel, 1].sum()
    print("     m in [%.0e, %.0e): n = %3d, 界/数值 min = %.6f, 加权均值 = %.6f"
          % (lo_m, hi_m, int(sel.sum()), float(rat[sel].min()), float(np.sum(w2*rat[sel]))))
