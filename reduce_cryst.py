#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""reduce_cryst.py --- 结晶型主项的归约定理: 量化 "Hales 稳定性 => 多大的 c_*"

框架 (定理 S + 引理 P + 尾界):
    E_Coul(n-1) >= sum_{i<j} F(h_ij),  h_ij = |x_i-x_j|/2.
尾界: P(t) >= N - k(t), k(t) = 极大 2t-分离集的大小; Hales: k <= N*theta*t^-3.

归约定理 (本脚本量化):
  固定 t0 in (theta^{1/3}, 1], 取极大 2t0-分离集 S, |S|=k, 最小距 d_S = 2t0(1+delta).
  (i)  Hales:  k <= N*theta*t0^-3*(1+delta)^-3,  故卫星数 N-k >= N(1-theta t0^-3 (1+delta)^-3).
  (ii) 每个卫星 z 有母点 x in S, d_z = dist(z,S) < 2t0; 记 u = d_z/(2t0) in [0,1).
       贡献 F(t0*u); 若 u > u_-(delta) 则 (fcc 局部结构) 存在另一格点 y 使
       |z-y| <= 2t0*w(u,delta) < 2t0, 再贡献 F(t0*w).
       u_-(delta) = D*c - sqrt(D^2 c^2 - (D^2-1)),  w = sqrt(D^2+u^2-2Duc),  D=(1+delta)(1+eta).
       (c = 1/sqrt(2) 是 fcc 12 近邻方向对球面的覆盖常数: max_j cos φ_j >= 1/sqrt(2).)
  (iii) 故  (1/N) sum F >= (1-theta t0^-3 (1+delta)^-3) * Phi(t0,delta;c,eta),
        Phi = min_{u in [0,1)} [ F(t0 u) + 1_{u>u_-} F(t0 w(u,delta)) ].
"""
import numpy as np
from multiprocessing import Pool
import ln_overlap5 as L

V1 = 4*np.pi/3
THETA = np.pi/np.sqrt(18.0)
CSTAR = 1.030398e-5
T0 = THETA**(1.0/3.0)
C0DIR = 1.0/np.sqrt(2.0)

HS = np.concatenate([np.linspace(0.01, 0.85, 85), np.linspace(0.86, 1.0, 36)])   # F_cert(0) 除零; h<0.01 用 F(0.01) 代替 (F 递减 => 保守)


def _F(h):
    return L.F_cert(float(h), nbins=100, e=0.003, M=32, Mb=16)


def u_minus(delta, c=C0DIR, eta=0.0):
    """返回 (u_-, u_+): w(u) < 1 <=> u in (u_-, u_+).  判别式 <= 0 时返回 (-1,-1)."""
    D = (1.0 + delta)*(1.0 + eta)
    disc = D*D*c*c - (D*D - 1.0)
    if disc <= 0.0:
        return -1.0, -1.0
    s = np.sqrt(disc)
    return D*c - s, D*c + s


def wfun(u, delta, c=C0DIR, eta=0.0):
    D = (1.0 + delta)*(1.0 + eta)
    return np.sqrt(np.maximum(D*D + u*u - 2.0*D*u*c, 0.0))


def Phi(t0, delta, hs, Fs, c=C0DIR, eta=0.0):
    """每个卫星的最小贡献: F(t0 u) + 1_{u in (u_-,u_+)} F(t0 w(u)).

    额外对只在 w(u) < 1 (即距离 < 2t0) 时存在, 故指示函数必须同时卡 u < u_+.
    """
    um, up = u_minus(delta, c, eta)
    us = np.linspace(0.0, 1.0, 4001)
    base = np.interp(t0*us, hs, Fs)
    if um < 0.0:
        return float(np.min(base))
    inb = (us > um) & (us < up)
    extra = np.where(inb, np.interp(t0*wfun(us, delta, c, eta), hs, Fs), 0.0)
    return float(np.min(base + extra))


def bound(t0, delta, hs, Fs, c=C0DIR, eta=0.0):
    fac = max(1.0 - THETA*t0**-3*(1.0 + delta)**-3, 0.0)
    return fac*Phi(t0, delta, hs, Fs, c, eta)

# --- 直接 F_cert 求值 (A1 修正: 插值只用于定位, 引用值用直接 F_cert) -------------

def F_direct(h):
    """直接调用 ln_overlap5.F_cert, 参数与 Fgrid.npz 完全相同 (nbins=100, e=0.003, M=32, Mb=16)."""
    h = float(h)
    if h >= 1.0:
        return 0.0
    return float(L.F_cert(h, nbins=100, e=0.003, M=32, jensen_rho=True, Mb=16, use_bnd=True))


def _job_direct(h):
    return F_direct(h)


def direct_batch(hs, procs=2):
    """对一组 h 直接求 F_cert (并行, 按 round(h,12) 去重). 返回 {round(h,12): F_cert(h)}."""
    want = {}
    for h in hs:
        k = round(float(h), 12)
        if k not in want:
            want[k] = float(h)
    keys = sorted(want)
    with Pool(procs) as p:
        vals = p.map(_job_direct, [want[k] for k in keys])
    return dict(zip(keys, vals))


def phi_pieces(t0, delta, c=C0DIR, eta=0.0):
    """定理 9.1 的 Phi_c = min_{u in [0,1)} [F(t0 u) + 1_{u in (u_-,u_+)} F(t0 w(u))] 的分段
    下界所需的全部自变量 h.  记 D = (1+delta)(1+eta), a = 2*D*c - 1.
      G0 = F(t0 u_-)                        u = u_- 及 u < u_-          (F 递减)
      G1 = F(t0) + F(t0 w(1))               a <= u < min(u_+,1)          (w(u) <= w(1))
      G2 = F(t0 min(a,1)) + F(t0)           u_- < u < a                  (w(u) <= 1)
      G3 = F(t0)                            u_+ <= u < 1  (仅当 u_+ < 1)
    判别式非正时 Phi_c = F(t0).  h < 0.01 时用 F(0.01) 代替 (F 递减, 保守).
    """
    t0 = float(t0)
    um, up = u_minus(delta, c, eta)
    if um < 0.0:
        return {'deg': t0}
    D = (1.0 + delta)*(1.0 + eta)
    a = 2.0*D*c - 1.0
    w1 = float(wfun(1.0, delta, c, eta))
    hs = {'G0': max(t0*um, 0.01), 'G1a': t0, 'G1b': t0*w1}
    if a > um:
        hs['G2a'] = t0*min(a, 1.0)
    if up < 1.0:
        hs['G3'] = t0
    return hs


def phi_eval(t0, delta, F, c=C0DIR, eta=0.0):
    """用 direct_batch 的结果 F 给出 Phi_c 的下界与各分段值."""
    t0 = float(t0)
    um, up = u_minus(delta, c, eta)
    if um < 0.0:
        v = F[round(t0, 12)]
        return v, {'deg': v, 'argmin': 'deg'}
    D = (1.0 + delta)*(1.0 + eta)
    a = 2.0*D*c - 1.0
    w1 = float(wfun(1.0, delta, c, eta))
    pieces = {'G0': F[round(max(t0*um, 0.01), 12)],
              'G1': F[round(t0, 12)] + F[round(t0*w1, 12)]}
    if a > um:
        pieces['G2'] = F[round(t0*min(a, 1.0), 12)] + F[round(t0, 12)]
    if up < 1.0:
        pieces['G3'] = F[round(t0, 12)]
    k = min(pieces, key=pieces.get)
    return pieces[k], dict(pieces, argmin=k, um=um, up=up, a=a, w1=w1)


def bound_eval(t0, delta, F, c=C0DIR, eta=0.0):
    """(1-theta t0^-3 (1+delta)^-3) * Phi_c 的下界, 用直接 F_cert."""
    fac = max(1.0 - THETA*t0**-3*(1.0 + delta)**-3, 0.0)
    phi, info = phi_eval(t0, delta, F, c, eta)
    return fac*phi, fac, phi, info


if __name__ == "__main__":
    print("="*82)
    print("reduce_cryst.py --- 结晶型主项的归约定理: Hales 稳定性 => 多大的 c_*")
    print("="*82)
    import os
    if os.path.exists("Fgrid.npz"):
        _d = np.load("Fgrid.npz"); Fs = _d["Fs"]
    else:
        with Pool(2) as p:
            Fs = np.array(p.map(_F, HS))
        np.savez("Fgrid.npz", hs=HS, Fs=Fs)
    print("F 网格: %d 点, F(0)=%.5e, F(0.5)=%.5e, F(0.9047)=%.5e, F(1)=%.5e"
          % (len(HS), Fs[0], float(np.interp(0.5, HS, Fs)), float(np.interp(T0, HS, Fs)), Fs[-1]))

    # --- 校验: 用尾界重算 c_* (应 ~1.03e-5) ---
    ts = np.linspace(T0, 1.0, 8001)
    Ft = np.interp(ts, HS, Fs)
    cstar = float(np.trapezoid(Ft*3*THETA*ts**-4, ts))
    print("校验 (尾界 LP 值): (1/N)∫F dB = %.5e   (定理 J 的双精度值 c_* = %.5e（未认证; 认证下界见 rigorous_cert.py）, 比值 %.3f)"
          % (cstar, CSTAR, cstar/CSTAR))

    # --- 普适粗界 (无 fcc 假设): (1-theta t0^-3) F(t0) ---
    t0s = np.linspace(T0, 1.0, 81)
    crude = np.array([(1 - THETA*t**-3)*float(np.interp(t, HS, Fs)) for t in t0s])
    i = int(np.argmax(crude))
    t0A = float(t0s[i]); crude_max = float(crude[i])
    print()
    print("A. 普适粗界 (只用 Hales, 无稳定性): max_t0 (1-theta t0^-3) F(t0) = %.5e  (t0=%.4f)"
          % (crude[i], t0s[i]))

    # --- 理想 fcc 情形 (c=1/sqrt(2), eta=0) ---
    deltas = np.linspace(0.0, 0.72, 73)
    best = (-1.0, None, None)
    tab = np.zeros((len(t0s), len(deltas)))
    for a, t in enumerate(t0s):
        for b, d in enumerate(deltas):
            v = bound(t, d, HS, Fs)
            tab[a, b] = v
            if v > best[0]:
                best = (v, t, d)
    print()
    print("B. 理想 fcc (c=1/sqrt(2)=%.5f, eta=0):" % C0DIR)
    print("   max_{t0,delta} (1-theta t0^-3 (1+delta)^-3) Phi = %.5e   (t0=%.4f, delta=%.4f)"
          % best)
    print("   = c_* 的 %.1f 倍;  = bcc E_Coul (2.769e-3) 的 %.3f"
          % (best[0]/CSTAR, best[0]/2.769e-3))
    print("   对照: 普适粗界 %.5e, LP 尾界值 %.5e" % (crude[i], cstar))
    print("   逐 delta 的最优 (固定 delta, 对 t0 最大化):")
    print("   %-8s %-13s %-10s %-10s" % ("delta", "bound", "t0*", "/c_*"))
    for b in range(0, len(deltas), 6):
        a = int(np.argmax(tab[:, b]))
        print("   %-8.3f %-13.5e %-10.4f %-10.2f" % (deltas[b], tab[a, b], t0s[a], tab[a, b]/CSTAR))

    # --- 稳定性退化: 方向覆盖常数 c 与近邻距离误差 eta ---
    print()
    print("C. 稳定性退化 (c = 1/sqrt(2) - eps1, eta = eps2; 对每个 (c,eta) 重新最大化 t0,delta):")
    print("   %-10s %-10s %-14s %-10s %-10s" % ("eps1", "eps2", "bound", "/c_*", "t0*,delta*"))
    deg_pts = []
    for eps1, eps2 in ((0.0, 0.0), (0.02, 0.0), (0.05, 0.0), (0.10, 0.0), (0.20, 0.0),
                       (0.0, 0.02), (0.0, 0.05), (0.0, 0.10),
                       (0.05, 0.05), (0.10, 0.10), (0.20, 0.20), (0.40, 0.40)):
        c = C0DIR - eps1
        bb = (-1.0, None, None)
        for a, t in enumerate(t0s[::2]):
            for d in deltas[::2]:
                v = bound(t, d, HS, Fs, c=c, eta=eps2)
                if v > bb[0]:
                    bb = (v, t, d)
        deg_pts.append((eps1, eps2, c, float(bb[1]), float(bb[2]), float(bb[0])))
        print("   %-10.2f %-10.2f %-14.5e %-10.2f t0=%.3f,delta=%.3f"
              % (eps1, eps2, bb[0], bb[0]/CSTAR, bb[1], bb[2]))

    # --- 松散堆积分支: 密度亏损 eta 给出更多卫星 ---
    print()
    print("D. 松散堆积分支 (无稳定性): 密度 <= theta-eta 时 bound = (1-(theta-eta) t0^-3) F(t0)")
    print("   %-10s %-14s %-10s" % ("eta", "bound", "t0*"))
    for eta in (0.01, 0.02, 0.05, 0.10, 0.20):
        vals = np.array([max(1 - (THETA - eta)*t**-3, 0.0)*float(np.interp(t, HS, Fs)) for t in t0s])
        j = int(np.argmax(vals))
        print("   %-10.2f %-14.5e %-10.4f  (= %.2f c_*)" % (eta, vals[j], t0s[j], vals[j]/CSTAR))

    # --- E. 直接 F_cert 重算 (A1): 论文 §9.3 / §10 / Remark 9.3 / 命题 9.4 的引用值 ---
    #     插值只用于定位 (t0, delta) 与 min 段; 引用值 = 直接调用 ln_overlap5.F_cert.
    print()
    print("E. 直接 F_cert 重算 (插值只用于定位, 引用值用直接 F_cert)")
    kap_pts = []
    for c, tag in ((0.75, ""), (C0DIR, "  (fcc)"), (0.70, ""), (0.65, ""),
                   (1.0/np.sqrt(3.0), "  (sc)"), (0.50, ""), (0.40, ""), (0.30, ""),
                   (0.20, ""), (0.10, ""), (0.0, "")):
        bb = (-1.0, None, None)
        for t in t0s[::2]:
            for d in deltas[::2]:
                v = bound(t, d, HS, Fs, c=c, eta=0.0)
                if v > bb[0]:
                    bb = (v, t, d)
        kap_pts.append((c, tag, float(bb[0]), float(bb[1]), float(bb[2])))
    del_pts = []
    for d in (0.0, 0.02, 0.05, 0.10, 0.14, 0.15, 0.19, 0.25, 0.30, 0.40, 0.50, 0.60, 0.70):
        del_pts.append((d, float(Phi(T0, d, HS, Fs)), float(bound(T0, d, HS, Fs))))
    a_bcc = (2*V1)**(1.0/3.0)
    h_nn = a_bcc*np.sqrt(3.0)/4.0
    delta_bcc = a_bcc/(2.0*T0) - 1.0
    c_sc = 1.0/np.sqrt(3.0)
    need = [t0A, h_nn] + [t0A + k*0.0003 for k in range(-10, 11)]
    for (c, tag, vi, t, d) in kap_pts:
        need += list(phi_pieces(t, d, c, 0.0).values())
    for (d, ph_i, bi) in del_pts:
        need += list(phi_pieces(T0, d, C0DIR, 0.0).values())
    for (eps1, eps2, c, t, d, vi) in deg_pts:
        need += list(phi_pieces(t, d, c, eps2).values())
    need += list(phi_pieces(T0, delta_bcc, c_sc, 0.0).values())
    Fd = direct_batch(need, procs=2)
    print("   直接求值的 h 个数 (去重后): %d" % len(Fd))
    for hh, tag in ((T0, "T0=theta^(1/3)"), (h_nn, "bcc h_nn")):
        _i = float(np.interp(hh, HS, Fs))
        _d = Fd[round(hh, 12)]
        print("   F_cert 直接 vs 插值 (%s, h=%.6f): 直接 %.10e  插值 %.10e  (插值高 %+.4f%%)"
              % (tag, hh, _d, _i, 100.0*(_i/_d - 1.0)))
    rels = []

    def _rel(vi, bd):
        if bd > 1e-12:
            r = 100.0*(vi/bd - 1.0)
            rels.append(r)
            return r
        return float("nan")

    def _scan_u(t, d, c, eta):
        """插值细扫 min_{u in (u_-, min(u_+,1))} [F(t u) + F(t w(u))] 的位置与内部余量."""
        um, up = u_minus(d, c, eta)
        if um < 0.0:
            return None
        hi = min(up, 1.0)
        uu = np.linspace(um, hi, 200001)[1:]
        g = np.interp(t*uu, HS, Fs) + np.interp(t*wfun(uu, d, c, eta), HS, Fs)
        i = int(np.argmin(g))
        inner = g[:-1] if hi >= 1.0 else g
        j = int(np.argmin(inner))
        return float(uu[i]), float(g[i]), float(uu[j]), float(inner[j])

    print("   min_{u} 位置核对 (插值细扫 200001 点, u_- < u <= min(u_+,1); inner = 去掉端点 u=1 后的内部):")
    print("   %-22s %-12s %-14s %-14s %-14s %-12s"
          % ("entry", "argmin_u", "g(argmin)", "inner_argmin_u", "inner_min", "inner/g"))
    _rows = ([("kappa=%.5f%s" % (c, tag), t, d, c, 0.0) for (c, tag, vi, t, d) in kap_pts]
             + [("delta=%.2f" % d, T0, d, C0DIR, 0.0) for (d, ph_i, bi) in del_pts]
             + [("deg e1=%.2f e2=%.2f" % (e1, e2), t, d, c, e2) for (e1, e2, c, t, d, vi) in deg_pts]
             + [("bcc (prop 9.4)", T0, delta_bcc, c_sc, 0.0)])
    for lab, t, d, c, eta in _rows:
        sc = _scan_u(t, d, c, eta)
        if sc is None:
            print("   %-22s %s" % (lab, "判别式非正 => 退化, Phi_c = F(t0)"))
        else:
            print("   %-22s %-12.6f %-14.5e %-14.6f %-14.5e %-12.6f"
                  % (lab, sc[0], sc[1], sc[2], sc[3], sc[3]/sc[1]))
    print("   主表 (kappa 行, eta=0):")
    print("   %-12s %-14s %-14s %-10s %-10s %-8s %-22s"
          % ("kappa", "bound_interp", "bound_direct", "/c_*", "rel%", "min", "(t0*,delta*)"))
    for (c, tag, vi, t, d) in kap_pts:
        bd, fac, phi, info = bound_eval(t, d, Fd, c, 0.0)
        print("   %-12.5f %-14.5e %-14.5e %-10.2f %+-10.4f %-8s (%.4f,%.3f)%s"
              % (c, vi, bd, bd/CSTAR, _rel(vi, bd), info["argmin"], t, d, tag))
    print("   delta 表 (t0 = T0, kappa = 1/sqrt2):")
    print("   %-8s %-10s %-14s %-14s %-16s %-10s"
          % ("delta", "u_-", "Phi_direct", "bound_direct", "bound_interp", "/c_*"))
    for (d, ph_i, bi) in del_pts:
        bd, fac, phi, info = bound_eval(T0, d, Fd, C0DIR, 0.0)
        um = info.get("um")
        print("   %-8.3f %-10s %-14.5e %-14.5e %-16.5e %-10.2f"
              % (d, ("%.4f" % um) if um is not None else "---", phi, bd, bi, bd/CSTAR))
    print("   退化表 (kappa = 1/sqrt2 - eps1, eta = eps2):")
    print("   %-8s %-8s %-14s %-14s %-10s %-10s %-8s"
          % ("eps1", "eps2", "bound_interp", "bound_direct", "/c_*", "rel%", "min"))
    for (eps1, eps2, c, t, d, vi) in deg_pts:
        bd, fac, phi, info = bound_eval(t, d, Fd, c, eps2)
        print("   %-8.2f %-8.2f %-14.5e %-14.5e %-10.2f %+-10.4f %-8s (t0=%.4f, delta=%.3f)"
              % (eps1, eps2, vi, bd, bd/CSTAR, _rel(vi, bd), info["argmin"], t, d))
    print("   命题 9.4 (bcc):")
    bd, fac, phi, info = bound_eval(T0, delta_bcc, Fd, c_sc, 0.0)
    pair = 4.0*Fd[round(h_nn, 12)]
    print("      bound = %.6e = %.2f c_*  (Phi = %.6e, fac = %.5f)" % (bd, bd/CSTAR, phi, fac))
    print("      4*F_cert(h_nn=%.6f) = %.6e   (插值 %.6e)"
          % (h_nn, pair, 4.0*float(np.interp(h_nn, HS, Fs))))
    print("      bound/actual = %.4f ; actual/bound = %.2f" % (bd/pair, pair/bd))
    vA = (1.0 - THETA*t0A**-3)*Fd[round(t0A, 12)]
    print("   Remark 9.3 粗界: 定位 t0=%.4f, 插值 %.5e -> 直接 %.5e = %.4f c_*"
          % (t0A, crude_max, vA, vA/CSTAR))
    loc = [((1.0 - THETA*(t0A + k*0.0003)**-3)*Fd[round(t0A + k*0.0003, 12)], t0A + k*0.0003)
           for k in range(-10, 11)]
    best = max(loc)
    print("   邻域扫描 t0 in [%.4f, %.4f] 步长 0.0003: 最大 %.5e = %.4f c_* at t0=%.4f"
          % (t0A - 0.003, t0A + 0.003, best[0], best[0]/CSTAR, best[1]))
    print("   插值 -> 直接 的相对差: 最大 %+.4f%%  最小 %+.4f%%  (n=%d)"
          % (max(rels), min(rels), len(rels)))
    print("="*82)
