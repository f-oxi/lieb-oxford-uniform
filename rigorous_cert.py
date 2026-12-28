#!/usr/bin/env python3
"""
rigorous_cert.py --- 定理 J 的独立严格实现 (区间算术 + 外向舍入)

目的: 不依赖 IEEE 双精度点值, 重新认证
      E_Coul(rho_0 (n-1)) >= c_* N,
      c_* = sum_k F_cert(t_{k+1}) * theta * (t_k^{-3} - t_{k+1}^{-3}).

严格性来源:
  * 所有网格点 (rho 节点, 子格右端点, r 分箱端点, h 网格) 取二进有理数 => 精确;
    掩码与分支比较因此是精确的, 不引入舍入.
  * pi, sqrt(18), theta^{1/3}, c 用精确有理数 (Fraction) 验证过的双精度区间.
  * 闭式 I(r,rho) / alpha_bar 用外向舍入区间算术 (numpy + nextafter).
  * 掩码求和 sum W_i v_i (W >= 0 精确, v in [lo,hi]) 用浮点求和 + 严格误差界
    (N+2)*u*sum|W_i v_i|, u = 2^-53.
  * 与论文定理 J 完全相同的界: (J1) r-方向 Jensen, (J2) 胞界 m = 角点值,
    A_i = 右端点子和, 权 rho1c rho2c 与 rho1lo rho2lo 精确.
  * 边界胞 (未完全落在 D_h 内) 直接丢弃 => 仍是严格下界, 损失 O(e).
  * t-方向取右端点 Riemann 和, 依据是 F 关于 h 递减 (论文定理 4.3, 层蛋糕证明).
"""
import sys
import time
import numpy as np
from fractions import Fraction as Fr
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, getcontext

getcontext().prec = 60


def dec_lo(x, sig):
    """向零截断到 sig 位有效数字 (用于下界, 保证打印值 <= 真值)."""
    d = Decimal(float(x))
    return d.quantize(Decimal(1).scaleb(d.adjusted() - sig + 1), rounding=ROUND_FLOOR)


def dec_hi(x, sig):
    """向上取整到 sig 位有效数字 (用于上界, 保证打印值 >= 真值)."""
    d = Decimal(float(x))
    return d.quantize(Decimal(1).scaleb(d.adjusted() - sig + 1), rounding=ROUND_CEILING)

U = 2.0 ** -53


def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


class Iv:
    """向量化区间 (lo, hi), 每个运算外向舍入 1 ulp."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=float)
        self.hi = self.lo.copy() if hi is None else np.asarray(hi, dtype=float)

    def __add__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(dn(self.lo + o.lo), up(self.hi + o.hi))

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(dn(o.lo - self.hi), up(o.hi - self.lo))

    def __mul__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return Iv(dn(lo), up(hi))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        if np.any((o.lo <= 0.0) & (o.hi >= 0.0)):
            raise ZeroDivisionError("interval divisor contains 0")
        q1 = self.lo / o.lo
        q2 = self.lo / o.hi
        q3 = self.hi / o.lo
        q4 = self.hi / o.hi
        lo = np.minimum(np.minimum(q1, q2), np.minimum(q3, q4))
        hi = np.maximum(np.maximum(q1, q2), np.maximum(q3, q4))
        return Iv(dn(lo), up(hi))

    def __getitem__(self, idx):
        return Iv(self.lo[idx], self.hi[idx])

    def sq(self):
        return self * self

    def cube(self):
        return self * self * self

    def pos(self):
        return Iv(np.maximum(self.lo, 0.0), np.maximum(self.hi, 0.0))


def iv_where(mask, a, b):
    return Iv(np.where(mask, a.lo, b.lo), np.where(mask, a.hi, b.hi))


# ---------------------------------------------------------------- 常数
PI_LO = float.fromhex("0x1.921fb54442d18p+1")
PI_HI = float.fromhex("0x1.921fb54442d19p+1")
PI_DEC = ("3.1415926535897932384626433832795028841971693993751058209749445923078164062862"
          "0899862803482534211706798214808651328230664709384460950582231725359408128481117"
          "4502841027019385211055596446229489549303819644288109756659334461284756482337861"
          "7831672716000118110654554366173915800782189290857211884829195236903886548011961"
          "448433665485541723195952")
_pi = Fr(PI_DEC)
assert Fr(PI_LO) < _pi < Fr(PI_HI), "pi enclosure failed"
PI = Iv(PI_LO, PI_HI)

SQ18_LO = float(np.sqrt(18.0))
SQ18_HI = up(SQ18_LO)
assert Fr(SQ18_LO) ** 2 < 18 < Fr(SQ18_HI) ** 2, "sqrt(18) enclosure failed"
SQ18 = Iv(SQ18_LO, SQ18_HI)

THETA = PI / SQ18


def iv_cbrt(x):
    xlo = float(x.lo)
    xhi = float(x.hi)
    lo = float(dn(float(np.cbrt(xlo))))
    hi = float(up(float(np.cbrt(xhi))))
    assert Fr(lo) ** 3 < Fr(xlo) and Fr(hi) ** 3 > Fr(xhi), "cbrt enclosure failed"
    return Iv(lo, hi)


THETA13 = iv_cbrt(THETA)
C_IV = iv_cbrt(Iv(3.0) / (Iv(4.0) * PI))
C0_IV = Iv(9.0) / (Iv(10.0) * C_IV)


# ---------------------------------------------------------------- 闭式
def Jfun_iv(r, rho):
    """cap 区域上 Vcap(r,1,rho)/r^2 的原函数 (差常数), 区间版. 要求 r>0, rho>0."""
    r2 = r.sq()
    r3 = r2 * r
    t = (Iv(0.0) - r3) + (Iv(4.0) * rho) * r2 \
        + (Iv(6.0) * (Iv(1.0) - rho.sq())) * r \
        + ((Iv(1.0) - rho).cube() * (rho + Iv(3.0))) / r
    return (PI / (Iv(12.0) * rho)) * t


def Ifun_iv(r, rho):
    """I(r,rho) = int_0^r Vcap(s,1,rho)/s^2 ds, 分段闭式, 区间版.

    r, rho 必须是精确二进数 (分支比较精确)."""
    r = np.asarray(r, dtype=float)
    rho = np.asarray(rho, dtype=float)
    rL = np.abs(1.0 - rho)
    rR = 1.0 + rho
    if np.any(rL == 0.0):
        raise ValueError("rho = 1 on the grid: pick e, M, Mb so that 1 is not a node")
    less = rho < 1.0
    rs = np.where(r > 0.0, r, 1.0)      # 只出现在会被丢弃的分支里
    zero = np.zeros_like(r)
    r_iv = Iv(rs)
    rho_iv = Iv(rho)
    rL_iv = Iv(rL)
    rR_iv = Iv(rR)
    two_pi_3 = (Iv(2.0) * PI) / Iv(3.0)
    four_pi_3 = (Iv(4.0) * PI) / Iv(3.0)
    base = iv_where(less, two_pi_3 * rL_iv.sq(), Iv(zero))
    JL = Jfun_iv(rL_iv, rho_iv)
    JR = Jfun_iv(rR_iv, rho_iv)
    cap = base + (Jfun_iv(r_iv, rho_iv) - JL)
    right = base + (JR - JL) - four_pi_3 * (Iv(1.0) / r_iv - Iv(1.0) / rR_iv)
    inside_low = iv_where(less, two_pi_3 * Iv(r).sq(), Iv(zero))
    return iv_where(r <= rL, inside_low, iv_where(r >= rR, right, cap))


def alpha_bar_iv(r0, r1, rho):
    """alpha_bar(rho) = (3/(4 pi)) (I(r1,rho) - I(r0,rho)) / ((r1^2-r0^2)/2), 区间版."""
    num = Ifun_iv(r1, rho) - Ifun_iv(r0, rho)
    den = (r1 * r1 - r0 * r0) / 2.0
    return (Iv(3.0) / (Iv(4.0) * PI)) * num / Iv(den)


def f_iv(a, b):
    return (a + b - Iv(1.0)).pos().sq()


def masked_sum_rig(W, lo, hi):
    """sum_i W_i v_i 的严格区间, W >= 0 精确, v in [lo, hi].

    乘积与求和都在双精度下做, 误差界:
      * 正规区: 相对误差 <= u = 2^-53, 逐项累加 => (N+2) u sum|W_i v_i|;
      * 次正规/下溢区: IEEE 保证绝对误差 <= 2^-1075, 另加 N * 5e-324;
      * 误差界本身用 (1+4u) 放大以覆盖其自身的舍入.
    """
    P_lo = W * lo
    P_hi = W * hi
    N = W.size
    s_lo = float(np.sum(P_lo))
    s_hi = float(np.sum(P_hi))
    a_lo = float(np.sum(np.abs(P_lo)))
    a_hi = float(np.sum(np.abs(P_hi)))
    tiny = 5e-324
    err_lo = (N + 2) * U * a_lo * (1.0 + 4.0 * U) + N * tiny
    err_hi = (N + 2) * U * a_hi * (1.0 + 4.0 * U) + N * tiny
    return Iv(dn(s_lo - err_lo), up(s_hi + err_hi))


# ---------------------------------------------------------------- 网格
class Rig:
    def __init__(self, e, M, rmax):
        self.e = float(e)
        self.M = int(M)
        self.n = int(np.ceil((1.0 + rmax) / e))
        self.nod = np.arange(self.n + 1) * e
        self.lo = self.nod[:-1]
        self.hi = self.nod[1:]
        self.cen = 0.5 * (self.lo + self.hi)
        self.sub = self.lo[:, None] + (np.arange(1, self.M + 1)[None, :] / self.M) * e
        corners = [(self.lo, self.lo), (self.hi, self.lo), (self.lo, self.hi), (self.hi, self.hi)]
        self.h_lo = np.max([np.abs(a[:, None] - b[None, :]) / 2.0 for a, b in corners], axis=0)
        self.h_hi = np.min([(a[:, None] + b[None, :]) / 2.0 for a, b in corners], axis=0)
        self.wc = self.cen[:, None] * self.cen[None, :]
        self.wl = self.lo[:, None] * self.lo[None, :]
        self.D = self.wc - self.wl
        assert np.all(self.D >= 0.0)

    def bin_arrays(self, r0, r1):
        m = int(np.searchsorted(self.nod, 1.0 + r1, side="right"))
        if m < 2:
            return m, None, None
        N = alpha_bar_iv(r0, r1, self.nod[1:m])
        S = Iv(np.zeros(m - 1))
        for j in range(self.M):
            S = S + alpha_bar_iv(r0, r1, self.sub[:m - 1, j])
        A = S / Iv(float(self.M))
        mlow = f_iv(N[:, None], N[None, :])
        favg = f_iv(A[:, None], A[None, :])
        return m, mlow, favg

    def F_cert(self, h, bins):
        if h >= 1.0:
            return Iv(0.0)
        tot = Iv(0.0)
        for (r0, r1, m, mlow, favg) in bins:
            if m < 2:
                continue
            sl = slice(0, m - 1)
            mask = (self.h_lo[sl, sl] <= h) & (h <= self.h_hi[sl, sl])
            Dm = self.D[sl, sl] * mask
            wlm = self.wl[sl, sl] * mask
            main = masked_sum_rig(Dm, mlow.lo, mlow.hi) + masked_sum_rig(wlm, favg.lo, favg.hi)
            psi = (PI / Iv(h)) * (main * Iv(self.e * self.e))
            tot = tot + psi * Iv((r1 * r1 - r0 * r0) / 2.0)
        return tot / (Iv(2.0) * PI)


def build_bins(K, dr):
    bins = []
    for k in range(K):
        r0 = k * dr
        r1 = (k + 1) * dr
        bins.append((r0, r1) + (None, None, None))
    return bins


def fill_bins(rig, bins):
    out = []
    for (r0, r1, _a, _b, _c) in bins:
        m, mlow, favg = rig.bin_arrays(r0, r1)
        out.append((r0, r1, m, mlow, favg))
    return out


def t_grid():
    k = int(np.floor(THETA13.hi * 65536.0)) + 1
    while True:
        cand = k / 65536.0
        if Fr(cand) > Fr(float(THETA13.hi)):
            T_LO = cand
            break
        k += 1
    DT = 1.0 / 8192.0
    nh = int(np.floor((1.0 - T_LO) / DT))
    t = T_LO + np.arange(nh + 1) * DT
    assert t[-1] <= 1.0
    return T_LO, DT, nh, t


def crosscheck(h_list, e, M, K, dr):
    """与 ln_overlap5 的浮点实现逐点比对 (同一 dyadic 参数, 不含边界子格)."""
    import ln_overlap5 as L
    rig = Rig(e, M, K * dr)
    bins = fill_bins(rig, build_bins(K, dr))
    worst = 0.0
    for h in h_list:
        mine = rig.F_cert(h, bins)
        C = L.Cell(h, e, K * dr, M, 8)
        tot = 0.0
        for k in range(K):
            r0 = k * dr
            r1 = (k + 1) * dr
            tot += C.psi_bin(r0, r1, True, False) * (r1 * r1 - r0 * r0) / 2.0
        ref = tot / (2.0 * np.pi)
        rel = abs(mine.lo - ref) / max(abs(ref), 1e-300)
        ok = (mine.lo <= ref * (1 + 1e-12) + 1e-300) and (ref <= mine.hi * (1 + 1e-12) + 1e-300)
        worst = max(worst, rel)
        print("   h=%.10f  ref=%.12e  mine=[%.12e, %.12e]  rel=%.2e  bracket=%s"
              % (h, ref, mine.lo, mine.hi, rel, ok))
    return worst


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "smoke"
    e = 3.0 / 512.0
    M = 16
    K = 81
    dr = 1.0 / 64.0
    print("pi   in [%.17g, %.17g]" % (PI_LO, PI_HI))
    print("th   in [%.17g, %.17g]" % (THETA.lo, THETA.hi))
    print("th13 in [%.17g, %.17g]" % (THETA13.lo, THETA13.hi))
    print("c    in [%.17g, %.17g]" % (C_IV.lo, C_IV.hi))
    print("C0   in [%.17g, %.17g]" % (C0_IV.lo, C0_IV.hi))
    T_LO, DT, nh, t = t_grid()
    print("t-grid: T_LO=%.17g (dyadic, > th13)  DT=%.17g  nh=%d  t_end=%.17g"
          % (T_LO, DT, nh, t[-1]))
    print("grid: e=%.17g  M=%d  K=%d  dr=%.17g  n=%d" % (e, M, K, dr, int(np.ceil((1 + K * dr) / e))))

    if mode == "smoke":
        t0 = time.time()
        worst = crosscheck([T_LO, 0.93, 0.96, 0.99], e, M, K, dr)
        print("crosscheck worst rel = %.3e   (%.1f s)" % (worst, time.time() - t0))
        return

    t0 = time.time()
    rig = Rig(e, M, K * dr)
    bins = fill_bins(rig, build_bins(K, dr))
    print("bins built: %.1f s" % (time.time() - t0))

    c_iv = Iv(0.0)
    t1 = time.time()
    for k in range(nh):
        Fk = rig.F_cert(t[k + 1], bins)
        w = THETA * (Iv(1.0) / Iv(t[k]).cube() - Iv(1.0) / Iv(t[k + 1]).cube())
        c_iv = c_iv + Fk * w
        if (k + 1) % 100 == 0:
            print("   k=%4d  c_lo=%.10e  (%.1f s)" % (k + 1, c_iv.lo, time.time() - t1), flush=True)
    dR = c_iv / C_IV
    bound = C0_IV - dR
    print("=" * 72)
    print("严格区间算术结果 (e=3/512, M=16, K=81, 无边界子格, nh=%d)" % nh)
    print("   c_*      >= %s   (exact %.17g)" % (dec_lo(c_iv.lo, 12), c_iv.lo))
    print("   delta_R  >= %s   (exact %.17g)" % (dec_lo(dR.lo, 12), dR.lo))
    print("   C0-dR    <= %s   (exact %.17g)" % (dec_hi(bound.hi, 15), bound.hi))
    print("   区间宽度: c_* %.3e   delta_R %.3e" % (c_iv.hi - c_iv.lo, dR.hi - dR.lo))
    print("   论文保守值 c_*=1.0303e-05, delta_R=1.6608e-05, C0-dR=1.4507761503")
    print("   总耗时 %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
