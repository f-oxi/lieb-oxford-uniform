# 怎么在别的机器上跑这两份 Lean 机检

仓库里有两份 Lean 4 文件:

- `LOcert.lean` —— 论文 Remark 5.5 的有理数证书 (16 条定理, `by decide`, 无公理);
- `formal/LOanalytic.lean` —— 解析链条里"方向逻辑"的机检影子 (86 条定理, 其中 41 条进 `#print axioms`, 类型 `Rat`, 用到 Lean 标准公理).

两份都只用 Lean 4 核心库: 不需要 Mathlib, 不需要 lake 工程.

## 1. 装什么

- Python 3.10+ (下面三个脚本只用标准库).
- Lean **4.32.2** (论文里写的就是这个版本, commit 35410a1f891b00c096849329e7e95da900f4c79d). 三条路线任选:
  - 有 conda / mamba: `mamba install -c conda-forge lean4=4.32.2` (最省事, 国内镜像也快);
  - 用 elan: `elan toolchain install leanprover/lean4:v4.32.2` (从 GitHub release 下载, 国内很慢);
  - 直接下 release 的 `lean-4.32.2-linux.zip` 解压, 把 `bin/` 加进 PATH.
- 仓库**不带**工具链 (约 909 MB), 所以要自己装. 别的 Lean 版本没测过; 4.32.2 能复现论文里的说法.

## 2. 在仓库根目录跑

    python3 check_cert.py
        # 不需要 Lean, 几秒钟. 预期: 16/16 PASS

    LEAN=/path/to/lean python3 verify_kernel.py
        # 约 1-2 分钟. 预期: VERIFY_KERNEL_PASS

    LEAN=/path/to/lean python3 formal/verify_analytic.py
        # 约 2-3 分钟 (要编译 17 次). 预期: VERIFY_ANALYTIC_PASS

    lean LOcert.lean
        # 预期: 无输出, 退出码 0

    lean formal/LOanalytic.lean
        # 预期: 只打印 41 行 "depends on axioms", 退出码 0

`LEAN=` 是必须的: 脚本默认找仓库根目录下的 `.lean4c/bin/lean`, 仓库里没有.
我这边跑出来的记录在 `results/verify_kernel.out` 与 `formal/verify_analytic.out`, 可以对照.

## 3. 这些检查说明什么, 不说明什么

说明:

- Lean 内核接受了这些证明; 没有 `sorry`, 没有自定义公理;
- 变异测试: 把定义或假设改坏之后必须编译失败, 所以定理确实依赖各自的假设与方向.

不说明:

- 不说明论文的解析论证正确. `formal/LOanalytic.lean` 只覆盖"方向逻辑", 类型是 `Rat` 而不是实数;
  连续测度、Cauchy-Schwarz、Stieltjes 积分都没有形式化;
- `LOcert.lean` 只覆盖有理记账, 不覆盖区间算术本身, 也不覆盖解析链条.

## 4. 常见问题

- `error while loading shared libraries`: lean 缺 libuv / libstdc++, 用 conda 装最省事.
- `找不到 lean 可执行文件`: 用 `LEAN=/path/to/lean` 指定.
- `maximum recursion depth`: `LOcert.lean` 里已经加了 `set_option maxRecDepth 50000`, 不该再出现.
