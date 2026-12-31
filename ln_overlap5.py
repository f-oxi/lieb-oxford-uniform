#!/usr/bin/env python3
"""
ln_overlap5.py --- 平滑重叠界 v5: r-积分与 rho-离散都改用 Jensen, 彻底去掉非严格环节

记号 (同 ln_overlap3/4):
    n_r(z) = (1/V_r) sum_i |B_r(z) ∩ B_1(x_i)| = sum_i a_i(z)
    D_r = ∫ (n_r - 1)^2,   E_Coul(n-1) = (1/2π) ∫_0^∞ r D_r dr      (定理 S)
    逐点引理 P:  sum_{i<j} (a_i+a_j-1)_+^2 <= (sum_i a_i - 1)_+^2
    ==> D_r >= sum_{i<j} Ψ(r, h_ij),  Ψ(r,h) = ∫ (α_r(ρ1)+α_r(ρ2)-1)_+^2 dz
        α_r(ρ) = |B_r(z) ∩ B_1(0)| / V_r   (|z| = ρ)
        二极坐标: dz = (π/h) ρ1 ρ2 dρ1 dρ2,  域 D_h = {|ρ1-ρ2| <= 2h <= ρ1+ρ2}

v4 的分箱界仍需 "事实 U" (固定 ρ, r -> α_r(ρ) 单峰, 只 numerically 核实过).
v5 连这一条也不需要, 因为 f(a,b) = (a+b-1)_+^2 是**凸**函数:

定理 J (严格).
  f(a,b) = (a+b-1)_+^2 在 [0,1]^2 上凸 (x -> x_+^2 凸, a+b-1 仿射).

  (J1) r-方向 Jensen. 对每个 bin [r_k, r_{k+1}] 与每个 (ρ1,ρ2):
        ∫_{r_k}^{r_{k+1}} r f(α_r(ρ1), α_r(ρ2)) dr
            >= ((r_{k+1}^2 - r_k^2)/2) * f(ᾱ_k(ρ1), ᾱ_k(ρ2)),
       其中 ᾱ_k(ρ) = (2/(r_{k+1}^2-r_k^2)) ∫_{r_k}^{r_{k+1}} r α_r(ρ) dr
                  = (3/(4π)) (I(r_{k+1},ρ) - I(r_k,ρ)) / ((r_{k+1}^2-r_k^2)/2),
       I(r,ρ) = ∫_0^r Vcap(s,1,ρ)/s^2 ds   (闭式, 见 Ifun; 分三段, 连续)
       **不需要 α_r 关于 r 的任何单调/单峰信息.**

  (J2) rho-方向 Jensen. ᾱ_k 关于 ρ 递减 (每个 α_r 关于 ρ 递减). 对完全落在 D_h 内的格子
       [ρ1lo,ρ1hi] x [ρ2lo,ρ2hi] (边长 e), 记 m = f(ᾱ_k(ρ1hi), ᾱ_k(ρ2hi)) (角点 = 最小),
       A_k[i] = (1/M) sum_{j=1}^M ᾱ_k(ρ_i + j e/M)   (递减函数的右端点子和, 严格下界), 则
        ∫∫ ρ1ρ2 f(ᾱ_k(ρ1),ᾱ_k(ρ2)) dρ1 dρ2
            >= e^2 [ m * ρ1c ρ2c + (f(A_k[i],A_k[j]) - m) * ρ1lo ρ2lo ].
       证明: ∫∫ρ1ρ2 g = m ρ1cρ2c e^2 + ∫∫ρ1ρ2 (g-m) >= m ρ1cρ2c e^2 + ρ1loρ2lo ∫∫(g-m),
             而 (1/e^2)∫∫g >= f(A_k[i],A_k[j]) (Jensen); 又 A_k[i] >= ᾱ_k(ρ_i,hi),
             故 f(A_k[i],A_k[j]) >= m. 误差 O(e^2) + O(e/M).

  (J3) t-方向. F 关于 h 严格递减: 令 f_r(z) = α_r(|z|) (径向递减), 则
        Ψ(r,h) = ∫ (f_r(z) + f_r(z-a) - 1)_+^2 dz = const + 2 (f_r * f_r)(|a|),  |a| = 2h,
       两个径向递减函数的卷积仍径向递减. 故 t-积分取右端点 = 下 Riemann 和, 严格.

  ==> E_Coul(n-1) >= c_* N,  c_* = sum_k F_cert(t_{k+1}) θ (t_k^{-3} - t_{k+1}^{-3}),
      F_cert(h) = (1/2π)(π/h) sum_k ((r_{k+1}^2-r_k^2)/2)
                  * sum_{cells ⊂ D_h} e^2 [ m ρ1cρ2c + (f_avg - m) ρ1loρ2lo ].
      全程只用: f 凸 (初等), α_r 关于 ρ 递减 (显然), 闭式 I(r,ρ). 无数值核实的单峰性.
"""
import numpy as np
from multiprocessing import Pool

trapz = getattr(np, "trapezoid", None) or np.trapz
V1 = 4*np.pi/3; c0 = (3/(4*np.pi))**(1/3); C0 = 0.9/c0
RMAX = 2.0**(1.0/3.0)


def Vcap(R1, R2, d):
    """两球 (半径 R1, R2, 圆心距 d) 的交集体积"""
    R1 = np.asarray(R1, float); R2 = np.asarray(R2, float)
    d = np.maximum(np.asarray(d, float), 1e-12)
    lo = np.abs(R1 - R2); hi = R1 + R2
    V = np.pi*(hi - d)**2*(d*d + 2*d*hi - 3*(R1 - R2)**2)/(12*d)
    V = np.where(d >= hi, 0.0, V)
    V = np.where(d <= lo, 4*np.pi/3*np.minimum(R1, R2)**3, V)
    return V


def alpha_r(r, rho):
    """α_r(ρ) = |B_r(z)∩B_1(0)|/V_r; r=0 时取极限 (ρ<1 时 1, ρ>1 时 0)"""
    r = np.asarray(r, float)
    if r.ndim == 0 and r <= 1e-12:
        return (np.asarray(rho, float) < 1.0).astype(float)
    return Vcap(r, 1.0, rho)/(4*np.pi*r**3/3)


def Jfun(r, rho):
    """cap 区域 (|1-ρ| < r < 1+ρ) 上 Vcap(r,1,ρ)/r^2 的原函数 (差一个常数).

    Vcap(r,1,ρ)/r^2 = (π/(12ρ)) [ -3r^2 + 8ρ r + 6(1-ρ^2) - (1-ρ)^3 (ρ+3)/r^2 ]"""
    # r 与 ρ 都夹到 1e-12: np.where 会先算完所有分支, 而 r=0 (首个 bin 的左端) 与 ρ=0 (网格原点)
    # 处的 Jfun 值都被丢弃, 只需避免 1/r 与 1/ρ 溢出. 实际用到的最小 r 是 bin 宽 (>=0.006),
    # 最小 ρ 是 e/M >= 4.7e-5, 都不受影响; ρ=1 时 (1-ρ)^3=0 使 1/r 项精确为 0.
    r = np.maximum(np.asarray(r, float), 1e-12)
    rho = np.maximum(np.asarray(rho, float), 1e-12)
    return (np.pi/(12*rho))*(
        -r**3 + 4*rho*r**2 + 6*(1 - rho**2)*r + (1 - rho)**3*(rho + 3)/r)


def Ifun(r, rho):
    """I(r,ρ) = ∫_0^r Vcap(s,1,ρ)/s^2 ds, 分段闭式 (连续).

    ρ<1: s<=1-ρ 时 V=(4π/3)s^3;  ρ>1: s<=ρ-1 时 V=0;  s>=1+ρ 时 V=4π/3."""
    r = np.asarray(r, float); rho = np.asarray(rho, float)
    r, rho = np.broadcast_arrays(r, rho)
    rL = np.abs(1.0 - rho); rR = 1.0 + rho
    base = np.where(rho < 1.0, (2*np.pi/3)*rL**2, 0.0)        # I(rL, ρ)
    JL = Jfun(rL, rho); JR = Jfun(rR, rho)
    cap = base + (Jfun(r, rho) - JL)
    right = base + (JR - JL) - (4*np.pi/3)*(1.0/np.maximum(r, 1e-300) - 1.0/rR)
    return np.where(r <= rL, np.where(rho < 1.0, (2*np.pi/3)*r**2, 0.0),
                    np.where(r >= rR, right, cap))


def alpha_bar(r0, r1, rho):
    """ᾱ(ρ) = (2/(r1^2-r0^2)) ∫_{r0}^{r1} r α_r(ρ) dr = (3/(4π))(I(r1,ρ)-I(r0,ρ))/((r1^2-r0^2)/2)"""
    return (3/(4*np.pi))*(Ifun(r1, rho) - Ifun(r0, rho))/((r1**2 - r0**2)/2)


def inD(x, y, h):
    return (np.abs(x - y) <= 2*h) & (x + y >= 2*h)


class Cell:
    """固定格距 e 的二极坐标网格; 与 r 无关的部分 (掩码/权) 只算一次"""

    def __init__(self, h, e, rmax=RMAX, M=32, Mb=8):
        self.h = h; self.e = e; self.M = M; self.Mb = Mb
        self.n = int(np.ceil((1.0 + rmax)/e))
        self.nod = np.arange(self.n + 1)*e
        lo = self.nod[:-1]; hi = self.nod[1:]
        c4 = (inD(lo[:, None], lo[None, :], h), inD(hi[:, None], lo[None, :], h),
              inD(lo[:, None], hi[None, :], h), inD(hi[:, None], hi[None, :], h))
        ok = c4[0] & c4[1] & c4[2] & c4[3]
        anyin = c4[0] | c4[1] | c4[2] | c4[3]
        cen = 0.5*(lo + hi)
        self.lo = lo; self.hi = hi; self.cen = cen; self.ok = ok
        self.wc = (cen[:, None]*cen[None, :])*ok     # ρ1c ρ2c  (胞平均权, 精确)
        self.wl = (lo[:, None]*lo[None, :])*ok       # ρ1lo ρ2lo (权下界)
        m = inD(cen[:, None], cen[None, :], h)
        self.we = (cen[:, None]*cen[None, :])*m      # 估计用 (中点)
        self.sub = lo[:, None] + (np.arange(1, M + 1)[None, :]/M)*e   # (n, M) 子格右端点
        # 边界胞 (未全在 D_h 内但至少一角在 D_h 内): 边界线 ρ1+ρ2=2h 恰穿过被积函数最大的
        # 区域, 丢掉它们是 O(e) 的主要损失. 改用 Mb x Mb 子格, 只计完全落在 D_h 内的子格
        # (角点值 m_S, 精确权 ρ1cρ2c), 损失降到 O(e/Mb). 掩码与权与 r 无关, 只算一次.
        bi, bj = np.nonzero(anyin & ~ok)
        self.bi = bi; self.bj = bj
        if len(bi) > 0 and Mb > 1:
            s = (np.arange(Mb + 1)/Mb)*e
            a = lo[bi][:, None] + s[None, :]              # (nb, Mb+1)
            b = lo[bj][:, None] + s[None, :]
            oks = (inD(a[:, :-1, None], b[:, None, :-1], h) & inD(a[:, 1:, None], b[:, None, :-1], h)
                   & inD(a[:, :-1, None], b[:, None, 1:], h) & inD(a[:, 1:, None], b[:, None, 1:], h))
            cs = ((np.arange(1, Mb + 1) - 0.5)/Mb)*e
            c1 = lo[bi][:, None] + cs[None, :]; c2 = lo[bj][:, None] + cs[None, :]
            self.wsub = (c1[:, :, None]*c2[:, None, :]*oks)*(e/Mb)**2   # (nb, Mb, Mb)
            self.subb = lo[:, None] + (np.arange(1, Mb + 1)[None, :]/Mb)*e
        else:
            self.wsub = None; self.subb = None

    def abar(self, r0, r1):
        """返回 (N, A): N = 节点值 ᾱ(ρ_i) (长 n+1); A = 胞平均严格下界 (长 n)"""
        N = alpha_bar(r0, r1, self.nod)
        A = np.mean(alpha_bar(r0, r1, self.sub), axis=1)
        return N, A

    def psi_bin(self, r0, r1, jensen_rho=True, use_bnd=True):
        """bin [r0,r1] 上 ∫∫ρ1ρ2 f(ᾱ(ρ1),ᾱ(ρ2)) dρ1dρ2 的严格下界 (定理 J2).
        支撑集: r<=r1 时 ρ>=1+r1 有 α_r(ρ)=0, 故只需 nod<=1+r1 的格子 (无损)."""
        m = int(np.searchsorted(self.nod, 1.0 + r1, side="right"))
        N, A = self.abar(r0, r1)
        main = 0.0
        if m >= 2:
            Nn = N[:m]
            mlow = np.maximum(Nn[1:, None] + Nn[None, 1:] - 1.0, 0.0)**2
            if jensen_rho:
                Aa = A[:m-1]
                favg = np.maximum(Aa[:, None] + Aa[None, :] - 1.0, 0.0)**2
                main = float(np.sum(self.wc[:m-1, :m-1]*mlow
                                    + self.wl[:m-1, :m-1]*(favg - mlow)))
            else:
                main = float(np.sum(self.wc[:m-1, :m-1]*mlow))
        bnd = 0.0
        if use_bnd and self.wsub is not None:
            sel = (self.bi <= m - 2) & (self.bj <= m - 2)
            if np.any(sel):
                Sb = alpha_bar(r0, r1, self.subb)
                sb = Sb[self.bi[sel]]; sc = Sb[self.bj[sel]]
                msub = np.maximum(sb[:, :, None] + sc[:, None, :] - 1.0, 0.0)**2
                bnd = float(np.sum(self.wsub[sel]*msub))
        return (np.pi/self.h)*(main*self.e*self.e + bnd)

    def psi_est(self, r):
        """中点规则估计 (非严格)"""
        m = int(np.searchsorted(self.cen, 1.0 + r, side="right"))
        if m < 1: return 0.0
        Ac = alpha_r(r, self.cen[:m])
        val = np.maximum(Ac[:, None] + Ac[None, :] - 1.0, 0.0)**2
        return (np.pi/self.h)*float(np.sum(self.we[:m, :m]*val))*self.e*self.e


_CELL = {}


def get_cell(h, e, M=32, Mb=8):
    key = (round(float(h), 12), float(e), int(M), int(Mb))
    C = _CELL.get(key)
    if C is None:
        if len(_CELL) >= 4: _CELL.clear()
        C = Cell(h, e, RMAX, M, Mb); _CELL[key] = C
    return C


def F_cert(h, nbins=100, e=0.003, M=32, jensen_rho=True, Mb=8, use_bnd=True):
    """定理 J 的严格下界 F(h) (J1 + J2 + 边界子格)."""
    if h >= 1.0: return 0.0
    C = get_cell(h, e, M, Mb)
    rs = np.linspace(0.0, RMAX, nbins + 1)
    tot = 0.0
    for k in range(nbins):
        tot += C.psi_bin(rs[k], rs[k+1], jensen_rho, use_bnd)*(rs[k+1]**2 - rs[k]**2)/2.0
    return tot/(2*np.pi)


def F_est(h, nr=100, e=0.003):
    if h >= 1.0: return 0.0
    C = get_cell(h, e)
    rs = np.linspace(0.0, RMAX, nr + 1)
    g = np.array([r*C.psi_est(r) for r in rs])
    return float(trapz(g, rs))/(2*np.pi)


def _job_F(args):
    h, e, nbins, M, Mb = args
    return h, F_cert(h, nbins, e, M, True, Mb, True)


def _job_Fest(args):
    h, e = args
    return h, F_est(h, 100, e)


def FC_grid(th, npt, nbins, e, pool=None, M=32, Mb=8):
    """在嵌套 t-网格 (npt 段) 上算 F_cert. 返回 (t, FC)."""
    t = np.linspace(th**(1.0/3.0), 1.0, npt + 1)
    jobs = [(float(x), e, nbins, M, Mb) for x in t]
    res = pool.map(_job_F, jobs) if pool is not None else [F_cert(*j) for j in jobs]
    return t, np.array([v for _, v in res])


def c_from_FC(th, t, FC, step=1):
    """只用每隔 step 个点 (嵌套网格) => nh = (len(t)-1)/step 段的下 Riemann 和, 严格."""
    ts = t[::step]; Fs = FC[::step]
    return float(np.sum(Fs[1:]*(th*(ts[:-1]**(-3) - ts[1:]**(-3)))))


def cstar(th, nh, nbins, e, pool=None, M=32, Mb=8, do_cert=True, do_est=False):
    """c_* = Σ_k F_cert(t_{k+1}) θ (t_k^{-3} - t_{k+1}^{-3});  F 递减 => 下 Riemann 和, 严格."""
    t = np.linspace(th**(1.0/3.0), 1.0, nh + 1)
    c_cert = float("nan"); c_est = float("nan")
    if do_cert:
        jobs = [(float(x), e, nbins, M, Mb) for x in t]
        res = pool.map(_job_F, jobs) if pool is not None else [F_cert(*j) for j in jobs]
        FC = np.array([v for _, v in res])
        c_cert = float(np.sum(FC[1:]*(th*(t[:-1]**(-3) - t[1:]**(-3)))))
    if do_est:
        jobs2 = [(float(x), e) for x in t]
        res2 = pool.map(_job_Fest, jobs2) if pool is not None else [F_est(*j) for j in jobs2]
        FE = np.array([v for _, v in res2])
        c_est = float(trapz(FE*(3*th*t**(-4)), t))
    return c_est, c_cert


# ============================== 数值核实 ==============================
def I_num(r, rho, n=400000):
    s = np.linspace(1e-9, r, n + 1); sm = 0.5*(s[:-1] + s[1:])
    return float(np.sum(Vcap(sm, 1.0, rho)/sm**2)*(r - 1e-9)/n)


def abar_num(r0, r1, rho, n=200000):
    s = np.linspace(r0, r1, n + 1); sm = 0.5*(s[:-1] + s[1:])
    return float(np.sum(sm*alpha_r(sm, rho))*(r1 - r0)/n)/((r1**2 - r0**2)/2)


def f2(a, b):
    return np.maximum(a + b - 1.0, 0.0)**2


if __name__ == "__main__":
    import time
    T0 = time.time()
    H0 = (np.pi/np.sqrt(18))**(1.0/3.0)
    TH_H = np.pi/np.sqrt(18)

    print("="*78)
    print("A. 闭式 I(r,ρ) = ∫_0^r Vcap(s,1,ρ)/s^2 ds 与 ᾱ(ρ) 的核实")
    print("   %-8s %-8s %-8s %16s %16s %11s" % ("r", "ρ", "区域", "闭式 I", "数值 I", "相对偏差"))
    worst = 0.0
    for (r, rho) in ((0.3, 0.9), (0.5, 1.1), (1.0, 1.2), (1.2, 0.7), (0.05, 0.95),
                     (1.25, 2.2), (0.8, 0.3), (1.1, 1.0), (2.0, 0.5)):
        a = float(Ifun(r, rho)); b = I_num(r, rho)
        rel = abs(a - b)/max(abs(b), 1e-12); worst = max(worst, rel)
        reg = "full" if (rho < 1 and r <= 1 - rho) else ("零" if (rho > 1 and r <= rho - 1)
              else ("cap" if r < 1 + rho else "V1"))
        print("   %-8.3f %-8.3f %-8s %16.9e %16.9e %11.2e" % (r, rho, reg, a, b, rel))
    print("   最大相对偏差 = %.2e" % worst)
    print("   %-8s %-8s %-8s %16s %16s %11s" % ("r0", "r1", "ρ", "闭式 ᾱ", "数值 ᾱ", "相对偏差"))
    worst = 0.0
    for (r0, r1, rho) in ((0.0, 0.0126, 0.9), (0.0, 0.0126, 1.05), (0.3, 0.3126, 0.8),
                          (0.9, 0.9126, 1.15), (0.0, 1.2599, 0.5), (0.0, 1.2599, 1.5),
                          (0.6, 0.6126, 0.99), (1.2, 1.2599, 2.1)):
        a = float(alpha_bar(r0, r1, rho)); b = abar_num(r0, r1, rho)
        rel = abs(a - b)/max(abs(b), 1e-12); worst = max(worst, rel)
        print("   %-8.4f %-8.4f %-8.3f %16.9e %16.9e %11.2e" % (r0, r1, rho, a, b, rel))
    print("   最大相对偏差 = %.2e" % worst)

    print()
    print("="*78)
    print("B. 定理 J1 (r-方向 Jensen) 的逐点核实: 细网格 r-积分 vs ((r1^2-r0^2)/2) f(ᾱ1,ᾱ2)")
    print("   %-8s %-8s %-7s %-7s %16s %16s %10s" % ("r0", "r1", "ρ1", "ρ2", "数值积分", "Jensen 界", "界/数值"))
    rng = np.random.default_rng(11)
    ratios = []; nbad = 0; ntot = 0
    for _ in range(2000):
        r0 = float(rng.random()*1.2); r1 = min(r0 + 0.006 + 0.03*rng.random(), RMAX)
        if r1 - r0 < 1e-6: continue
        p1 = 0.4 + 1.0*rng.random(); p2 = 0.4 + 1.0*rng.random()
        s = np.linspace(r0, r1, 2001); sm = 0.5*(s[:-1] + s[1:])
        num = float(np.sum(sm*f2(alpha_r(sm, p1), alpha_r(sm, p2)))*(r1 - r0)/2000)
        jb = ((r1**2 - r0**2)/2)*float(f2(alpha_bar(r0, r1, p1), alpha_bar(r0, r1, p2)))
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
    print("C. F_cert(h) 的收敛性 (h = (π/√18)^{1/3} = %.6f)" % H0)
    print("   变体: 角点 = 只用 m·ρ1cρ2c; +ρJ = 加 ρ-Jensen; +边界 = 加边界胞子格 (Mb=8)")
    print("   %-8s %-7s %-12s %15s %11s %8s" % ("e", "nbins", "变体", "F_cert", "cert/est", "秒"))
    fe15 = F_est(H0, 100, 0.0015); fe3 = F_est(H0, 100, 0.003)
    for e in (0.003, 0.0015):
        fe = fe3 if e == 0.003 else fe15
        for nb in (100, 200):
            for nm, kw in (("角点", dict(M=1, jensen_rho=False, use_bnd=False)),
                           ("+ρJ", dict(M=32, jensen_rho=True, use_bnd=False)),
                           ("+ρJ+边界", dict(M=32, jensen_rho=True, use_bnd=True, Mb=8)),
                           ("+ρJ+边界16", dict(M=32, jensen_rho=True, use_bnd=True, Mb=16))):
                t0 = time.time(); v = F_cert(H0, nb, e, **kw); dt = time.time() - t0
                print("   %-8.4f %-7d %-12s %15.7e %11.5f %8.2f" % (e, nb, nm, v, v/fe, dt))
    print("   F_est(e=0.003) = %.7e   F_est(e=0.0015) = %.7e   (中点+梯形, 非严格)" % (fe3, fe15))

    print()
    print("="*78)
    print("D. 新常数 c_* (定理 J: r-Jensen + ρ-Jensen + 边界子格; 不等式链严格, 浮点求值未认证)")
    print("   c_* = Σ_k F_cert(t_{k+1}) θ (t_k^{-3} - t_{k+1}^{-3});  F 递减 => 下 Riemann 和, 严格")
    print("   t-网格嵌套: 一次算 npt+1 个点, 即可读出 nh = npt/8, npt/4, npt/2, npt 的下和")
    print("   %-10s %-14s %-8s %-6s %-4s %-6s %13s %13s %19s" % (
        "theta", "来源", "e", "nbins", "Mb", "nh", "c_* 双精度", "delta_R", "C_LO <="))
    best = None
    with Pool(2) as pool:
        for (e, nb, Mb, npt) in ((0.003, 100, 16, 400), (0.0015, 100, 16, 200)):
            t0 = time.time()
            t, FC = FC_grid(TH_H, npt, nb, e, pool, 32, Mb)
            dt = time.time() - t0
            for step in (8, 4, 2, 1):
                nh = npt//step
                if nh < 50: continue
                cc = c_from_FC(TH_H, t, FC, step)
                print("   %-10.6f %-14s %-8.4f %-6d %-4d %-6d %13.6e %13.6e %19.13f" % (
                    TH_H, "Hales", e, nb, Mb, nh, cc, cc/c0, C0-cc/c0))
                if best is None or cc > best[0]: best = (cc, e, nb, Mb, nh)
            print("      [e=%.4f: %d 个 t 点, %.0f s]" % (e, npt + 1, dt))
        for (e, nh) in ((0.003, 50), (0.0015, 50)):
            t0 = time.time()
            ce, _ = cstar(TH_H, nh, 100, e, pool, do_cert=False, do_est=True)
            print("   [估计, 非严格] e=%.4f nh=%d: c_* 估计 = %.5e  (%.0f s)" % (e, nh, ce, time.time()-t0))
        for th, nm in ((5/(4*np.sqrt(2)), "Blichfeldt"), (25/27, "论文 Lemma S12")):
            t0 = time.time()
            ce, cc = cstar(th, 50, 100, 0.003, pool, 32, 16)
            print("   %-10.6f %-14s %-8.4f %-6d %-4d %-6d %13.6e %13.6e %19.13f  (%.0f s)" % (
                th, nm, 0.003, 100, 16, 50, cc, cc/c0, C0-cc/c0, time.time()-t0))

    print()
    print("="*78)
    print("E. 汇总 (Hales θ = π/√18)")
    print("   ln_overlap3 端点最小下界 (依赖 rΨ 二维单峰, 仅数值核实, 未认证): c_* = 8.2531e-06")
    print("   ln_overlap3 估计 (中点 + 梯形, 非严格):                    c_* = 1.0395e-05")
    print("   本脚本 定理 J 的双精度值 (不等式链只依赖 f 凸 + α_r 关于 ρ 递减 + 闭式 I; 浮点求值未认证):")
    print("       c_* = %.4e  (e=%.4f, nbins=%d, Mb=%d, nh=%d)" % (best[0], best[1], best[2], best[3], best[4]))
    print("   新值 / 旧端点下界 = %.4f" % (best[0]/8.2531e-6))
    print("   新值 / 旧估计   = %.4f" % (best[0]/1.0395e-5))
    print("   delta_R = c_*/c0 = %.4e   =>  C_LO <= %.13f" % (best[0]/c0, C0 - best[0]/c0))
    print("   旧:      delta_R = 1.3304e-05  =>  C_LO <= 1.4507794547420")
    print("   战略上限 delta_R <= 4.46e-3, 还差 %.2e 倍" % (4.46e-3/(best[0]/c0)))
    print("   总耗时 %.0f s" % (time.time()-T0))
