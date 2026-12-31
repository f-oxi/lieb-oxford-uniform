#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""reduce_cryst2.py --- 归约定理的补充核查: (i) bcc 的极大分离集是 sc 子晶格 (c=1/sqrt3, 非近最优);
(ii) 界随方向覆盖常数 c 的退化表; (iii) 界与实际对和的一致性."""
import os
import numpy as np
from multiprocessing import Pool
import ln_overlap5 as L
import reduce_cryst as R

V1 = 4*np.pi/3
THETA = np.pi/np.sqrt(18.0)
CSTAR = 1.030398e-5
T0 = THETA**(1.0/3.0)
CFCC = 1.0/np.sqrt(2.0)   # fcc: 12 nearest-neighbour directions (cuboctahedron)
CSC = 1.0/np.sqrt(3.0)    # sc: 6 axial neighbours
CACHE = "Fgrid.npz"


def Fgrid():
    if os.path.exists(CACHE):
        d = np.load(CACHE)
        return d["hs"], d["Fs"]
    with Pool(2) as p:
        Fs = np.array(p.map(R._F, R.HS))
    np.savez(CACHE, hs=R.HS, Fs=Fs)
    return R.HS, Fs


if __name__ == "__main__":
    hs, Fs = Fgrid()
    F = lambda h: float(np.interp(h, hs, Fs))
    print("="*82)
    print("reduce_cryst2.py --- 归约定理补充核查")
    print("="*82)

    # ---- (i) bcc: 极大 2t0-分离集 (t0 = theta^{1/3}) 是 sc 子晶格 ----
    a_bcc = (2*V1)**(1/3)
    d1 = a_bcc*np.sqrt(3)/2      # 最近邻 1.759
    d2 = a_bcc                   # 次近邻 2.031
    t0 = T0
    delta = d2/(2*t0) - 1.0
    c_sc = 1.0/np.sqrt(3.0)
    kfrac = 0.5                  # 极大分离集 = 一个子晶格, k = N/2
    rhoS = kfrac*t0**3           # 球半径 t0 的堆积密度
    h_nn = d1/2
    actual = 4*F(h_nn)           # bcc: 4 nearest-neighbour pairs per particle (z/2, z=8)
    print("bcc (密度 1): a=%.5f, 最近邻 d1=%.5f, 次近邻 d2=%.5f, t0=theta^{1/3}=%.5f" % (a_bcc, d1, d2, t0))
    print("  2t0 = %.5f 落在 (d1, d2) 内 => 极大 2t0-分离集 = 一个子晶格 (sc, 间距 d2), k = N/2" % (2*t0))
    print("  该堆积 (球半径 t0) 的密度 rho_S = %.4f  (Hales 上限 theta = %.4f; 远非近最优)" % (rhoS, THETA))
    print("  松散度 delta = d2/(2t0) - 1 = %.5f; 方向覆盖常数 c = 1/sqrt3 = %.5f (sc 的 6 个轴向近邻)" % (delta, c_sc))
    bnd = R.bound(t0, delta, hs, Fs, c=c_sc, eta=0.0)
    fac_hales = 1.0 - THETA*t0**-3*(1.0 + delta)**-3
    fac_true = 1.0 - rhoS/t0**3
    print("  归约界 (c=1/sqrt3): (1-theta t0^-3 (1+delta)^-3) Phi = %.5e  (= %.2f c_*)" % (bnd, bnd/CSTAR))
    print("     其中 Hales 给的卫星数因子 = %.5f, 真实卫星数因子 (1-rho_S t0^-3) = %.5f" % (fac_hales, fac_true))
    print("     Phi(t0,delta;c=1/sqrt3) = %.5e" % R.Phi(t0, delta, hs, Fs, c=c_sc, eta=0.0))
    print("  bcc 实际对和 4*F(h_nn=%.4f) = %.5e   (归约界/实际 = %.4f, 应 <= 1)" % (h_nn, actual, bnd/actual))
    print("  => 归约界对 bcc 成立但远不紧 (差 %.1f 倍): 真实卫星全在 u=%.4f, 而界的 min 落在 u->1"
          % (actual/bnd, d1/(2*t0)))

    # ---- (ii) 界随 c 的退化 (eta=0) ----
    print()
    print("界 max_{t0,delta} (1-theta t0^-3 (1+delta)^-3) Phi 随方向覆盖常数 c 的变化 (eta=0):")
    print("   %-12s %-14s %-10s %-10s %-22s" % ("c", "bound", "/c_*", "t0*", "delta*"))
    t0s = np.linspace(T0, 1.0, 41)
    deltas = np.linspace(0.0, 0.72, 37)
    kap_pts = []
    for c, tag in ((0.75, ""), (CFCC, "  (fcc)"), (0.70, ""), (0.65, ""), (CSC, "  (sc)"),
                   (0.50, ""), (0.40, ""), (0.30, ""), (0.20, ""), (0.10, ""), (0.0, "")):
        bb = (-1.0, None, None)
        for t in t0s:
            for d in deltas:
                v = R.bound(t, d, hs, Fs, c=c, eta=0.0)
                if v > bb[0]:
                    bb = (v, t, d)
        kap_pts.append((c, tag, float(bb[0]), float(bb[1]), float(bb[2])))
        print("   %-12.5f %-14.5e %-10.2f %-10.4f %-22s" % (c, bb[0], bb[0]/CSTAR, bb[1], "%.3f%s" % (bb[2], tag)))

    # ---- (iii) u_- 与 Phi 的结构 (理想 fcc) ----
    print()
    print("理想 fcc (c=1/sqrt(2)) 的逐 delta 结构 (t0 = theta^{1/3}):")
    print("   %-8s %-10s %-12s %-14s %-10s" % ("delta", "u_-", "Phi", "bound", "/c_*"))
    del_pts = []
    for d in (0.0, 0.02, 0.05, 0.10, 0.14, 0.15, 0.19, 0.25, 0.30, 0.40, 0.50, 0.60, 0.70):
        um, up = R.u_minus(d)
        ph = R.Phi(T0, d, hs, Fs)
        bd = R.bound(T0, d, hs, Fs)
        del_pts.append((d, float(ph), float(bd)))
        print("   %-8.3f %-10s %-12.5e %-14.5e %-10.2f"
              % (d, ("%.4f" % um) if um >= 0.0 else "---", ph, bd, bd/CSTAR))

    # ---- (iv) 直接 F_cert 重算 (A1): 论文 §9.3 主表 / delta 表 / 命题 9.4 的引用值 ----
    print()
    print("(iv) 直接 F_cert 重算 (插值只用于定位, 引用值用直接 F_cert)")
    need = [h_nn]
    for (c, tag, vi, t, d) in kap_pts:
        need += list(R.phi_pieces(t, d, c, 0.0).values())
    for (d, ph_i, bi) in del_pts:
        need += list(R.phi_pieces(T0, d, CFCC, 0.0).values())
    need += list(R.phi_pieces(t0, delta, c_sc, 0.0).values())
    Fd = R.direct_batch(need, procs=2)
    print("   直接求值的 h 个数 (去重后): %d" % len(Fd))
    rels = []

    def _rel(vi, bd):
        if bd > 1e-12:
            r = 100.0*(vi/bd - 1.0)
            rels.append(r)
            return r
        return float("nan")

    print("   主表 (kappa 行, eta=0):")
    print("   %-12s %-14s %-14s %-10s %-10s %-8s %-22s"
          % ("kappa", "bound_interp", "bound_direct", "/c_*", "rel%", "min", "(t0*,delta*)"))
    for (c, tag, vi, t, d) in kap_pts:
        bd, fac, phi, info = R.bound_eval(t, d, Fd, c, 0.0)
        print("   %-12.5f %-14.5e %-14.5e %-10.2f %+-10.4f %-8s (%.4f,%.3f)%s"
              % (c, vi, bd, bd/CSTAR, _rel(vi, bd), info["argmin"], t, d, tag))
    print("   delta 表 (t0 = T0, kappa = 1/sqrt2):")
    print("   %-8s %-10s %-14s %-14s %-16s %-10s"
          % ("delta", "u_-", "Phi_direct", "bound_direct", "bound_interp", "/c_*"))
    for (d, ph_i, bi) in del_pts:
        bd, fac, phi, info = R.bound_eval(T0, d, Fd, CFCC, 0.0)
        um = info.get("um")
        print("   %-8.3f %-10s %-14.5e %-14.5e %-16.5e %-10.2f"
              % (d, ("%.4f" % um) if um is not None else "---", phi, bd, bi, bd/CSTAR))
    print("   命题 9.4 (bcc):")
    bd, fac, phi, info = R.bound_eval(t0, delta, Fd, c_sc, 0.0)
    pair = 4.0*Fd[round(h_nn, 12)]
    print("      bound = %.6e = %.2f c_*  (Phi = %.6e, fac = %.5f)" % (bd, bd/CSTAR, phi, fac))
    print("      4*F_cert(h_nn=%.6f) = %.6e   (插值 %.6e)"
          % (h_nn, pair, 4.0*float(np.interp(h_nn, hs, Fs))))
    print("      bound/actual = %.4f ; actual/bound = %.2f" % (bd/pair, pair/bd))
    print("   插值 -> 直接 的相对差: 最大 %+.4f%%  最小 %+.4f%%  (n=%d)"
          % (max(rels), min(rels), len(rels)))
    print("="*82)
