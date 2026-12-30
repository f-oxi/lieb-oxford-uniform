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
    print("校验 (尾界 LP 值): (1/N)∫F dB = %.5e   (定理 J 的严格界 c_* = %.5e, 比值 %.3f)"
          % (cstar, CSTAR, cstar/CSTAR))

    # --- 普适粗界 (无 fcc 假设): (1-theta t0^-3) F(t0) ---
    t0s = np.linspace(T0, 1.0, 81)
    crude = np.array([(1 - THETA*t**-3)*float(np.interp(t, HS, Fs)) for t in t0s])
    i = int(np.argmax(crude))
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
    print("="*82)
