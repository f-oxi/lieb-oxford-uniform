# A certified decrement below the ion-sphere value for the uniform electron gas

论文《A certified decrement below the ion-sphere value for the uniform electron gas》
（Lyuguang Zhu）
的配套代码与数据。

预印本：`hexagon:2612.10023v4`。论文以公开的版本为准。

## 目录

    paper/            论文 LaTeX 源码（main.tex + 11 个 sec_*.tex）
    *.py              论文 Reproducibility 一节点名的 15 个脚本
    LOcert.lean       Remark 5.5 的 Lean 4 有理数证书（16 条定理，by decide，无公理）
    CERT_README.md    证书覆盖/不覆盖的范围、验证结果、复现方法
    RUN_FORMALIZATION.md  在别的机器上跑通两份 Lean 机检的步骤
    formal/           解析链条方向逻辑的 Lean 4 形式化（LOanalytic.lean，86 条定理，其中 41 条列入 #print axioms 检查，Rat；论文 §11 引用）
    mathlib_port/     三条方向陈述的 Mathlib 重述（Port.lean，实数，Lean 4.36.0 + Mathlib 4.36.0；论文 Reproducibility 一节引用）
    cert_dump.json    区间认证的精确二进有理数数据（含 780 个逐项下界）
    Fgrid.npz         F_cert 在 [0.01,1] 上的 121 点网格
    results/          论文表格与常数背后的原始输出（13 个 .out）
    requirements.txt  LICENSE  .gitignore

脚本一览（与论文 Reproducibility 一节一致）：

| 脚本 | 作用 |
|---|---|
| `ln_overlap5.py` | 定理 J 的 F_cert、闭式与认证求和 |
| `ln_overlap5_final.py` | 最终配置与收敛表 |
| `ln_overlap5_verify.py` | 两个逐点/逐格不等式与闭式的检查 |
| `ln_overlap5_cellcheck.py` | 逐格紧性检查 |
| `reduce_cryst.py` | 化简定理与换算表 |
| `reduce_cryst2.py` | bcc 检验 |
| `turan_sharp.py` | dimer 族 |
| `diag_tail.py` | 对角尾项的注记 |
| `gap_side2.py` | gap-side 表与相应命题 |
| `voronoi_bridge.py` | Voronoi 桥接命题 |
| `rigorous_cert.py` | Remark 5.5 的独立区间算术认证 |
| `cert_dump.py` | 导出精确有理数数据 → `cert_dump.json` |
| `gen_lean_cert.py` | 由 `cert_dump.json` 生成 `LOcert.lean` |
| `check_cert.py` | 用 Python 精确整数独立验算证书的 16 条不等式 |
| `verify_kernel.py` | Lean 内核检查 + 公理检查 + 3 个变异测试 |

依赖关系：这些脚本只互相 import `ln_overlap5`、`reduce_cryst`、`rigorous_cert`，外部只用 numpy、scipy
与标准库；读取的数据只有 `Fgrid.npz` 与 `cert_dump.json`（相对路径），在仓库根目录直接运行即可。

## 复现

    python3 -m pip install -r requirements.txt    # Python 3.11；numpy 2.4.6，scipy 1.17.1

    python3 ln_overlap5_final.py     # 最终配置与收敛表（论文的 801 点认证运行在两核上约 1359 秒）
    python3 rigorous_cert.py full    # Remark 5.5 的区间算术认证（约 1 分钟）
    python3 cert_dump.py             # 导出 cert_dump.json（约 1 分钟）
    python3 gen_lean_cert.py         # 重新生成 LOcert.lean

## 验证 Lean 证书

    lean LOcert.lean          # 退出码 0、无输出（用 Lean 4.32.2 验证过；只需 Lean 4 核心，不需要 Mathlib 或 lake）
    python3 check_cert.py     # 不需要 Lean：Python 精确整数独立验算，16/16 通过
    python3 verify_kernel.py  # 需要 lean（可用 LEAN=/path/to/lean 指定）：内核检查 + 公理检查 + 3 个变异测试
    lean formal/LOanalytic.lean        # 方向逻辑的形式化：退出码 0（Lean 4 核心，无需 Mathlib）
    python3 formal/verify_analytic.py  # 编译 + 公理检查 + 16 个变异测试（可用 LEAN= 指定 lean）

证书检查什么、不检查什么，见 `CERT_README.md`；本轮的验证记录见 `results/verify_kernel.out`。

`formal/LOanalytic.lean` 覆盖什么、不覆盖什么，见 `formal/README.md`；验证记录见 `formal/verify_analytic.out`。

## results/ 里的输出（13 个 .out）

- `results/v5.out` 是 `ln_overlap5.py` 较早的一次运行（e=0.003、nh=400，总耗时 1588 s）。论文 §5 装填常数表的
  Blichfeldt 行（2.248640e-07）与 Lemma S12 行（2.841497e-08），以及 §5.3 与 §10 引用的中点估计
  1.0395e-05（e=0.003）与 1.041e-05（e=0.0015）出自它。它汇总段的 c_* = 1.0277e-05 是该次运行的低分辨率值；论文正文的最终值
  1.0304e-05 来自 `results/v5_final.out`（nh=800）。
- `results/gap_capacity.out` 给出论文 §8 表格用的精确间隙体积（sc 0.158416、fcc 0.079142、bcc 0.083702）。
  生成它的脚本不在本仓库里：论文 §11 只列了 15 个脚本，仓库根目录的脚本与该列表逐一对应。
- 仍然没有对应输出的数：论文 §5.3 的约化分辨率对照（8.8454e-6、9.9854e-6 与 12.9%、13.4%、2.7%、1.8%）。
- 措辞：脚本里把全分辨率双精度值 c_* = 1.0304e-5 标为「双精度值（未认证）」，认证下界
  9.00698010285e-6 由 `rigorous_cert.py`（区间算术）与 `LOcert.lean` 给出。`results/turan_sharp.out`、
  `results/v5_final.out`、`results/v5.out` 是改措辞之前生成的（论文 §11 引用了前两份的耗时，不能重跑），
  其中仍写着「严格界」，数值没有变。


## 环境

- Python 3.11.2，numpy 2.4.6，scipy 1.17.1
- 证书：Lean 4.32.2（commit 35410a1f891b00c096849329e7e95da900f4c79d）

## 许可证

- 代码与数据：保留所有权利（见 `LICENSE`）。
- 论文正文与 PDF：以投稿时选择的许可为准。

## 隐私说明

为避免邮箱被爬取，`paper/main.tex` 的仓库副本删掉了作者邮箱（只保留署名）；
带邮箱的版本是 Hexagon 上的投稿版。

## English summary

Companion code and data for "A certified decrement below the ion-sphere value for the uniform
electron gas" (Lyuguang Zhu). Preprint: `hexagon:2612.10023v4`.

- `paper/` holds the LaTeX sources. The 15 Python scripts at the repository root are exactly
  those listed in the Reproducibility section of the paper; `results/` holds the raw outputs
  behind the paper's tables and constants.
- Reproduce: `pip install -r requirements.txt`, then `python3 ln_overlap5_final.py` and
  `python3 rigorous_cert.py full`.
- `LOcert.lean` is a Lean 4 core certificate (no Mathlib) for the rational bookkeeping of
  Remark 5.5: `lean LOcert.lean` exits 0 with no output (verified with Lean 4.32.2). See
  `CERT_README.md` for what it does and does not cover.
- `formal/LOanalytic.lean` machine-checks the direction logic of Theorem F, of (5.49), of
  the multi-point discrete Jensen step, of the corollary LP step and of the Turán tail
  arithmetic over `Rat` (86 theorems, 41 of them in the `#print axioms` check, no Mathlib). It does not
  formalize the analytic chain; see `formal/README.md` for the exact scope. The paper cites
  this file in the Reproducibility section.
- `mathlib_port/Port.lean` re-proves over the reals, with Mathlib, three directional
  statements used in the paper (convexity of f and the finite-sum Jensen step, the Turán tail
  arithmetic, the discrete layer-cake direction). It is a new proof of those statements, not a
  verification of the paper's arguments; see `mathlib_port/README.md` for the
  exact scope. The paper cites this file.
- License: code and data are all rights reserved; the paper text follows the license chosen at deposit.
