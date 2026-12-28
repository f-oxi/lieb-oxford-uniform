#!/usr/bin/env python3
"""cert_dump.py --- 导出区间认证的精确二进有理数数据, 供 Lean 4 证书生成使用.

与 rigorous_cert.py 的 full 模式做完全相同的计算, 但把结果写成精确有理数
(分子/分母字符串) 与十六进制浮点, 存入 cert_dump.json:
  * pi, sqrt(18), theta, theta^{1/3}, c, C0 的区间端点;
  * 最终 c_*, delta_R, C0-delta_R 的区间端点;
  * 外层求和的 nh 个逐项下界 (用于在 Lean 里复核累加).
LOcert.lean 由 gen_lean_cert.py 从这个文件生成.
"""
import json
import time
from fractions import Fraction as Fr
import rigorous_cert as R


def q(x):
    x = float(x)
    f = Fr(x)
    return {"hex": x.hex(), "num": str(f.numerator), "den": str(f.denominator)}


def main():
    e = 3.0 / 512.0
    M = 16
    K = 81
    dr = 1.0 / 64.0
    T_LO, DT, nh, t = R.t_grid()
    t0 = time.time()
    rig = R.Rig(e, M, K * dr)
    bins = R.fill_bins(rig, R.build_bins(K, dr))
    print("bins built: %.1f s" % (time.time() - t0), flush=True)
    c_iv = R.Iv(0.0)
    terms = []
    for k in range(nh):
        Fk = rig.F_cert(t[k + 1], bins)
        w = R.THETA * (R.Iv(1.0) / R.Iv(t[k]).cube() - R.Iv(1.0) / R.Iv(t[k + 1]).cube())
        term = Fk * w
        terms.append(float(term.lo))
        c_iv = c_iv + term
        if (k + 1) % 200 == 0:
            print("   k=%4d c_lo=%.10e (%.1f s)" % (k + 1, c_iv.lo, time.time() - t0), flush=True)
    dR = c_iv / R.C_IV
    bound = R.C0_IV - dR
    data = {
        "params": {"e": q(e), "M": M, "K": K, "dr": q(dr), "nh": nh,
                   "T_LO": q(T_LO), "DT": q(DT)},
        "pi": [q(R.PI_LO), q(R.PI_HI)],
        "sq18": [q(R.SQ18_LO), q(R.SQ18_HI)],
        "theta": [q(R.THETA.lo), q(R.THETA.hi)],
        "theta13": [q(R.THETA13.lo), q(R.THETA13.hi)],
        "c": [q(R.C_IV.lo), q(R.C_IV.hi)],
        "C0": [q(R.C0_IV.lo), q(R.C0_IV.hi)],
        "cstar": [q(c_iv.lo), q(c_iv.hi)],
        "deltaR": [q(dR.lo), q(dR.hi)],
        "bound": [q(bound.lo), q(bound.hi)],
        "terms_lo": [q(x) for x in terms],
    }
    with open("cert_dump.json", "w") as fh:
        json.dump(data, fh)
    print("c_*      >= %.17g" % c_iv.lo)
    print("delta_R  >= %.17g" % dR.lo)
    print("C0-dR    <= %.17g" % bound.hi)
    print("terms: %d   total %.1f s" % (len(terms), time.time() - t0))


if __name__ == "__main__":
    main()
