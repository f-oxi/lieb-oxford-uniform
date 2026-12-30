#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gap_side2.py --- 间隙侧第二版 (常规胞 + 细网格).

(A) r=0: D_0 >= 2|G| 的严格论证 (n 取整数值) 与网格伪影核实;
(B) r>0: 逐点 (n_r-1)_+^2 >= (n_r-1)_+ 失效 => 8.4 的证明不成立; 积分版 D_r >= 2|G_r| 的数值;
(C) 硬间隙 M_G, 软间隙 Q_r 的 r-积分, 与 E_Coul 对照; 浴缸原理的形状损失.
"""
import numpy as np
from scipy.spatial import cKDTree
import ln_overlap5 as L

V1 = 4*np.pi/3
THETA = np.pi/np.sqrt(18.0)
CSTAR = 1.030398e-5
GAMMA_THETA = 0.625*THETA + 0.5 - 1.125*THETA**(1.0/3.0) - 0.25*THETA*np.log(THETA)
EC = {"bcc": 2.769e-3, "fcc": 3.366e-3, "sc": 1.326e-2}

RS = [0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.04, 0.05, 0.06, 0.07, 0.08, 0.09,
      0.1, 0.12, 0.14, 0.16, 0.18, 0.2, 0.23, 0.26, 0.3, 0.34, 0.38, 0.42, 0.46,
      0.5, 0.55, 0.6, 0.7, 0.8, 0.9, 1.0, 1.2]


def cell(kind):
    if kind == "bcc":
        a = (2*V1)**(1/3); base = np.array([[0, 0, 0], [.5, .5, .5]])
    elif kind == "fcc":
        a = (4*V1)**(1/3); base = np.array([[0, 0, 0], [.5, .5, 0], [.5, 0, .5], [0, .5, .5]])
    else:
        a = V1**(1/3); base = np.array([[0, 0, 0]])
    return a, base*a, len(base)


def images(a, pts, rmax):
    out = []
    for i in range(-3, 4):
        for j in range(-3, 4):
            for k in range(-3, 4):
                for p in pts:
                    q = p + a*np.array([i, j, k], float)
                    d = np.sqrt(np.sum(np.maximum(np.abs(q - a/2) - a/2, 0.0)**2))
                    if d < 1.0 + rmax:
                        out.append(q)
    return np.array(out)


def gridpts(a, Mc):
    g = (np.arange(Mc) + 0.5)/Mc*a
    return np.stack(np.meshgrid(g, g, g, indexing="ij"), axis=-1).reshape(-1, 3)


def Phi_bathtub(avol):
    """浴缸原理: 体积 avol 的间隙的最优形状给 M_G >= Phi(avol)."""
    R = (1.0 + 3*avol/(4*np.pi))**(1.0/3.0)
    rho = np.linspace(1.0, R, 40001)
    return 4*np.pi*float(np.trapezoid((rho - 1.0)**2*rho**2, rho))


def capvol(h, R=1.0):
    """volume of the cap of a ball of radius R beyond distance h"""
    return (np.pi/3)*(R - h)**2*(2*R + h) if h < R else 0.0


def gamma_exact(kind):
    """exact gap-volume fraction |G|/|Lambda| = z*cap(h_1)/V_1.

    In the three cubic lattices the unit balls overlap only in nearest-neighbour
    pairs, so |G|/N = (z/2) V_lens(1,1,d_1) = z cap(d_1/2).
    """
    a, pts, Zp = cell(kind)
    if kind == "bcc":
        z, h1 = 8, a*np.sqrt(3.0)/4.0
    elif kind == "fcc":
        z, h1 = 12, a/(2.0*np.sqrt(2.0))
    else:
        z, h1 = 6, a/2.0
    return z*capvol(h1)/V1


if __name__ == "__main__":
    print("="*82)
    print("gap_side2.py --- 间隙侧第二版 (常规胞 + 细网格)")
    print("="*82)
    MGZ = {}
    for kind in ("bcc", "fcc", "sc"):
        a, pts, Zp = cell(kind)
        V = a**3
        imgs = images(a, pts, max(RS))
        print()
        print("### %s: 常规胞 a=%.5f, 胞内 %d 点, 胞体积 %.5f = %.4f V_1, 像点数 %d"
              % (kind, a, Zp, V, V/V1, len(imgs)))

        # ---------------- (A) r=0, 细网格 ----------------
        Mc = 128
        Z = gridpts(a, Mc); dv = (a/Mc)**3
        n0 = np.zeros(len(Z))
        dmin = np.full(len(Z), np.inf)
        for q in imgs:
            d = np.sqrt(np.sum((Z - q)**2, axis=1))
            n0 += (d < 1.0)
            dmin = np.minimum(dmin, d)
        G0 = float(np.sum(n0 == 0))*dv
        D0 = float(np.sum((n0 - 1.0)**2))*dv
        Lp = float(np.sum(np.maximum(n0 - 1.0, 0.0)))*dv
        L2 = float(np.sum(np.maximum(n0 - 1.0, 0.0)**2))*dv
        Im = float(np.sum(n0 - 1.0))*dv
        MG = float(np.sum(np.maximum(dmin - 1.0, 0.0)**2))*dv
        MGZ[kind] = MG/Zp
        gam = G0/V
        print("  (A) r=0 (Mc=%d, 间距 %.5f):" % (Mc, a/Mc))
        print("      |G|/V = %.6f   M_G/Z = %.5e   D_0/Z = %.5e   2|G|/Z = %.5e"
              % (gam, MG/Zp, D0/Zp, 2*G0/Zp))
        print("      ∫(n-1)dv/Z        = %+.4e   (连续极限应为 0; 网格伪影)" % (Im/Zp))
        print("      ∫(n-1)_+ dv/Z     = %.5e" % (Lp/Zp))
        print("      ∫(n-1)_+^2 dv/Z   = %.5e" % (L2/Zp))
        print("      差 [L2-Lp]/Z      = %+.4e  (逐点整数值 => 恒 >= 0)" % ((L2 - Lp)/Zp))
        print("      恒等式 D_0-2|G| = ∫(n-1)dv + [L2-Lp]:  %.5e  vs  %.5e   (残差 %.1e)"
              % ((D0 - 2*G0)/Zp, (Im + (L2 - Lp))/Zp, abs((D0 - 2*G0) - (Im + (L2 - Lp)))/Zp))
        print("      逐点 (n-1)_+^2 >= (n-1)_+ : %s" % bool(np.all(np.maximum(n0 - 1, 0)**2 >= np.maximum(n0 - 1, 0))))
        print("      网格上 D_0 >= 2|G| ? %s   (连续极限: 成立, ∫(n-1)=0 且 (n-1)_+ 为非负整数)"
              % ("OK" if D0 >= 2*G0 else "FAIL = 网格伪影, 幅度 %.2e" % abs((D0 - 2*G0)/Zp)))

        # ---------------- (B)(C) r>0 ----------------
        Mc2 = 64
        Z2 = gridpts(a, Mc2); dv2 = (a/Mc2)**3
        D2 = np.empty((len(Z2), len(imgs)))
        for j, q in enumerate(imgs):
            D2[:, j] = np.sqrt(np.sum((Z2 - q)**2, axis=1))
        dmin2 = D2.min(axis=1)
        n0b = np.sum(D2 < 1.0, axis=1).astype(float)
        G0b = float(np.sum(n0b == 0))*dv2
        D0b = float(np.sum((n0b - 1.0)**2))*dv2
        D0pb = float(np.sum(np.maximum(n0b - 1.0, 0.0)**2))*dv2
        rows = []
        print("  (B) r>0 (Mc=%d, 间距 %.5f):" % (Mc2, a/Mc2))
        print("      %-7s %-13s %-13s %-13s %-13s %-10s %-9s" %
              ("r", "Q_r/Z", "D_r^+/Z", "D_r/Z", "|G_r|/Z", "D_r/2|G_r|", "逐点违例"))
        for r in RS:
            n = L.alpha_r(r, D2).sum(axis=1)
            Q = float(np.sum(np.maximum(1.0 - n, 0.0)**2))*dv2
            Dp = float(np.sum(np.maximum(n - 1.0, 0.0)**2))*dv2
            Dt = float(np.sum((n - 1.0)**2))*dv2
            Gr = float(np.sum(dmin2 >= 1.0 + r))*dv2
            viol = float(np.mean((n > 1.0) & (n < 2.0)))
            rows.append((r, Q, Dp, Dt, Gr, viol))
            print("      %-7.3f %-13.5e %-13.5e %-13.5e %-13.5e %-10s %-9.4f"
                  % (r, Q/Zp, Dp/Zp, Dt/Zp, Gr/Zp,
                     ("%.3f" % (Dt/(2*Gr))) if Gr > 1e-12 else "inf", viol))

        rr = np.array([0.0] + [x[0] for x in rows])
        Qv = np.array([G0b] + [x[1] for x in rows])
        Dpv = np.array([D0pb] + [x[2] for x in rows])
        Dtv = np.array([D0b] + [x[3] for x in rows])
        Gv = np.array([G0b] + [x[4] for x in rows])
        Egap_soft = float(np.trapezoid(rr*Qv, rr))/(2*np.pi)/Zp
        Eov = float(np.trapezoid(rr*Dpv, rr))/(2*np.pi)/Zp
        Etot = float(np.trapezoid(rr*Dtv, rr))/(2*np.pi)/Zp
        Egap_hard = float(np.trapezoid(rr*Gv, rr))/(2*np.pi)/Zp
        # 尾 (r > 1.2): 用最后两点的指数衰减外推
        lam = np.log(max(Qv[-2], 1e-300)/max(Qv[-1], 1e-300))/(rr[-1] - rr[-2])
        tail_soft = (Qv[-1]*(rr[-1]/lam + 1.0/lam**2))/(2*np.pi)/Zp if lam > 0 else 0.0
        lam2 = np.log(max(Dtv[-2], 1e-300)/max(Dtv[-1], 1e-300))/(rr[-1] - rr[-2])
        tail_tot = (Dtv[-1]*(rr[-1]/lam2 + 1.0/lam2**2))/(2*np.pi)/Zp if lam2 > 0 else 0.0
        print("  (C) r-积分 (梯形, 33 点 + r=0 端点, 尾用指数外推):")
        print("      软间隙 (1/2π)∫r Q_r dr /Z      = %.5e   (尾 %+.2e)" % (Egap_soft, tail_soft))
        print("      重叠侧 (1/2π)∫r D_r^+ dr /Z    = %.5e" % Eov)
        print("      总     (1/2π)∫r D_r dr /Z      = %.5e   (尾 %+.2e)" % (Etot, tail_tot))
        print("      参考 E_Coul(%s)                 = %.5e" % (kind, EC[kind]))
        print("      硬间隙 (1/2π)∫r|G_r|dr /Z      = %.5e" % Egap_hard)
        print("      核对 (1/4π)M_G/Z                = %.5e   (应相等)" % (MG/(4*np.pi*Zp)))
        print("      软/硬 = %.2f 倍" % (Egap_soft/max(Egap_hard, 1e-300)))
        print("      间隙侧潜力: 软 %.1f 倍 c_*, 硬 %.2f 倍 c_*" % (Egap_soft/CSTAR, Egap_hard/CSTAR))
        print("      软间隙占 E_Coul 的 %.1f%%, 重叠侧占 %.1f%%"
              % (100*Egap_soft/EC[kind], 100*Eov/EC[kind]))

    print()
    print("="*82)
    print("D. 浴缸原理的形状损失 (M_G >= Z*Phi(a), a = 每粒子间隙体积)")
    print("   %-28s %-13s %-13s %-13s" % ("情形", "a", "Phi(a)", "(1/4π)Phi(a)"))
    for tag, gv in (("Hales 界 Γ(θ)", GAMMA_THETA), ("fcc 精确 γ", gamma_exact("fcc")),
                    ("bcc 精确 γ", gamma_exact("bcc"))):
        av = gv*V1
        P = Phi_bathtub(av)
        print("   %-28s %-13.5e %-13.5e %-13.5e  (= %.3g c_*)"
              % (tag, av, P, P/(4*np.pi), P/(4*np.pi)/CSTAR))
    print("   晶体实测 M_G/Z: bcc %.5e, fcc %.5e, sc %.5e (见上)" % (MGZ["bcc"], MGZ["fcc"], MGZ["sc"]))
    print("   注: 即使间隙体积界改进到 fcc 精确值, 浴缸原理仍只给上表 fcc/bcc 行的 (1/4π)Phi,")
    print("       因为浴缸取的是最优形状 (球), 而晶体的间隙是薄网络:")
    for kind in ("fcc", "bcc"):
        print("   形状损失 %s: (M_G/Z)/Phi(a) = %.1f 倍"
              % (kind, MGZ[kind]/Phi_bathtub(gamma_exact(kind)*V1)))
    print("="*82)
