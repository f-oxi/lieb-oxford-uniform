#!/usr/bin/env python3
"""
ln_overlap5_final.py --- 定理 J 的最终最细配置 (Hales θ = π/√18)

e=0.003, nbins=100, M=32, Mb=16, 嵌套 t-网格 npt=800 => nh = 100/200/400/800.
同时报告 F_cert 关于 t 的二阶差分符号 (凸性诊断; 凸性成立时中点法则才是二阶严格下界).
"""
import time
import numpy as np
from multiprocessing import Pool
import ln_overlap5 as L

c0 = L.c0; C0 = L.C0
TH_H = np.pi/np.sqrt(18)
T0 = time.time()
print("="*78)
print("最终最细配置: Hales θ=π/√18, e=0.003, nbins=100, M=32, Mb=16, npt=800")
print("   %-6s %14s %14s %19s" % ("nh", "c_* 双精度", "delta_R", "C_LO <="))
best = None
with Pool(2) as pool:
    t, FC = L.FC_grid(TH_H, 800, 100, 0.003, pool, 32, 16)
    print("   [801 个 t 点, %.0f s]" % (time.time() - T0))
    for step in (8, 4, 2, 1):
        nh = 800//step
        cc = L.c_from_FC(TH_H, t, FC, step)
        print("   %-6d %14.6e %14.6e %19.13f" % (nh, cc, cc/c0, C0 - cc/c0))
        if best is None or cc > best[0]: best = (cc, nh)
    d2 = np.diff(FC, 2)
    print("   凸性诊断: F_cert 关于 t 的二阶差分 min = %.3e, 负值个数 = %d / %d"
          % (d2.min(), int(np.sum(d2 < 0)), len(d2)))
    print("   (负值个数 = 0 则数值上凸; 但中点法则要成为严格下界需先证明凸性)")
print()
print("   最好: c_* = %.6e (nh=%d)  =>  delta_R = %.6e,  C_LO <= %.13f"
      % (best[0], best[1], best[0]/c0, C0 - best[0]/c0))
print("   与 ln_overlap3 端点下界 8.2531e-06（仅数值核实, 未认证）之比 = %.4f" % (best[0]/8.2531e-6))
print("   与 ln_overlap3 估计   1.0395e-05 之比 = %.4f" % (best[0]/1.0395e-5))
print("   总耗时 %.0f s" % (time.time() - T0))
