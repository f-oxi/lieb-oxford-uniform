# LOcert.lean —— Remark 5.5 的有理数证书（Lean 4 核心）

## 这是什么

把区间算术认证（rigorous_cert.py，论文 Remark 5.5 / eq:rigorous）用到的**全部常数包络**与
**最终记账**化成精确有理数不等式，写成一个只依赖 Lean 4 核心（不引 Mathlib、不需要 lake 工程）的
文件 LOcert.lean，每条定理用 by decide 交给内核归约，不引入任何公理。

所有数值按 2^128 定点化为 Nat（二进有理数在该尺度下精确）；逐项下界里含次正规数
（最小到 -4.9e-324），单独按 2^160 向下取整成 Int，并显式检查
sum_k floor(t_k 2^160) >= ceil(cstarLo 2^160)，由此严格推出 sum_k t_k >= cstarLo。

## 覆盖范围

机检（16 条定理）：

1. sqrt(18)、theta^{1/3}、c = (3/(4 pi))^{1/3}、C0 = 9/(10 c) 的包络，各自化为闭合有理不等式；
2. t-网格起点 >= theta^{1/3}、终点 <= 1；
3. 780 个逐项下界的精确求和 >= 累积得到的 c_* 下界（复核累加步骤）；
4. 论文 Remark 5.5 引用的三个十进制常数：
   c_* >= 9.00698010285e-06，delta_R >= 1.45191794557e-05，C0 - delta_R <= 1.45077823943537。

不覆盖（如实说明）：

- 区间算术本身（定理 J 的 Jensen 界、闭式、F_cert 的求值）与论文的解析链条；
- pi 的包络是本文件的**输入**（标准双精度包络，已由 rigorous_cert.py 用 400 位十进制展开在精确有理算术下核对）；
- 从这些有理不等式到 sqrt(18)、theta^{1/3}、c、C0 的实数陈述，依赖幂的单调性（未形式化）。

## 验证结果（已完成）

工具链：Lean 4.32.2（commit 35410a1f891b00c096849329e7e95da900f4c79d，Release），
取自 conda-forge 的 lean4-4.32.2-h6c1889d_0.conda（sha256 e57f8a945613f6c970427994987415825d530c3f84afbcc6fcd874a8404231f4，
与 anaconda 官方值一致）；运行时依赖 libstdcxx 15.3.0 / libgcc 15.3.0 / libuv 1.52.1 / gmp 6.3.0 /
openssl 3.5.10 / libzlib 1.3.2。

    lean LOcert.lean        # 退出码 0，无任何输出

verify_kernel.py 一次跑完四件事（输出见 results/verify_kernel.out）：

1. 内核检查：exit 0、无输出；
2. 公理检查：对 16 条定理逐条 `#print axioms`，全部 "does not depend on any axioms"；
3. 变异测试（确认检查不是空的）：
   - 把第 400 个逐项下界改成 -1e40 → `aggregation` 的命题被判定为假；
   - 把 sq18Hi 调小 1e-15 → `sq18_upper` 被判定为假；
   - 把 1.45077823943537 的最后一位改小 → `bound_claim` 被判定为假；
4. Python 侧独立验算 check_cert.py：解析 LOcert.lean，用精确整数逐条重算，16/16 PASS。

说明：`aggregation` 之前有一行 `set_option maxRecDepth 50000`。默认 512 不够
（Lean 4.32.2 下实测 5000 足够、2000 不够），这只是 elaborator 的递归预算，与内核检查无关；
内核里对该不等式的归约照常进行。

未在其他 Lean 版本上测试；文件只用 Nat/Int/List、def、theorem、by decide，语法在 4.x 各版本稳定。

## 这一轮顺带发现并修掉的真问题

1. 论文原先印的是 c_* >= 9.0069801029e-06 与 delta_R >= 1.4519179456e-05，这两个十进制是
   **向上舍入**的（精确下界分别是 9.006980102857927e-06 与 1.4519179455793407e-05），因此
   作为下界并不成立。已改为向下截断的值（上界相应向上取整），并在 Remark 5.5 中写明截断方向；
   rigorous_cert.py 的打印也改成安全方向，重跑后输出已刷新。
2. LOcert.lean 里 sq18 定理上方连着两个 `/--` 文档注释，Lean 报语法错误；已删掉多余的那个。
3. 780 项求和的 `by decide` 在默认 maxRecDepth=512 下报 "maximum recursion depth has been reached"；
   已加 `set_option maxRecDepth 50000`。

## 文件

- cert_dump.py -> cert_dump.json：区间认证的精确二进有理数数据（含 780 个逐项下界）
- gen_lean_cert.py -> LOcert.lean：证书生成器
- check_cert.py：独立验算器（Python 精确整数）
- verify_kernel.py：内核检查 + 公理检查 + 变异测试（需要本机有 lean；可用环境变量 LEAN 指定路径）
- results/verify_kernel.out：上述脚本的输出

## 如何在别处复现

    lean LOcert.lean                      # 任意较新的 Lean 4（无需 Mathlib / lake）
    python3 check_cert.py                 # 只需要 Python
    python3 verify_kernel.py              # 需要 lean；也可用 LEAN=/path/to/lean python3 verify_kernel.py

如果手边没有 Lean：工具链取自 conda-forge 的 lean4-4.32.2-h6c1889d_0.conda（sha256 见上），
解包后只需 bin + libleanshared.so + lib/lean/Init + lib/lean/Std（合计约 909 MB）；
拉取与解包脚本不随本仓库提供。原先从 GitHub release 下载 lean-4.8.0-linux.zip 的路线
带宽只有 1-5 MB/min，弃用。
