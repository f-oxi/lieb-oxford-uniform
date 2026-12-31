# LOanalytic.lean —— 解析链条中"方向逻辑"的形式化（Lean 4 核心，Rat）

## 这是什么

论文里有五处最容易出错的**方向**问题：定理 F 的符号与支集条件、定理 J 式 (5.49) 的角点最小与右端点和、
(5.48)–(5.49) 里 Jensen 不等式的方向、推论 LP 里 P ≥ B 与 −F′ ≥ 0 的配合、
Turán 尾界 (5.42)–(5.43) 的单调性。这个文件把这几处的**组合与序逻辑**抽出来，
在 Lean 4 核心库（不引 Mathlib、不需要 lake）里证掉，类型用 `Rat`。
文件无 `sorry`，无自定义公理。

配套：`LOanalytic.lean`（证明）、`verify_analytic.py`（复核脚本）、`verify_analytic.out`（复核输出）。

## 覆盖（机检）

| 论文位置 | 定理 | 依赖的输入 |
|---|---|---|
| 定理 F 的 Ψ ≥ 0 | `psi_nonneg` / `psiFn_nonneg` | 每个 φ_i ≥ 0 |
| supp Ψ ⊂ {n ≥ 2} 的组合核心 | `psi_eq_zero_of_single` / `psiFn_eq_zero_of_single` | 其余项在该点为 0 |
| p(y) 必须是逐点最大 | `constant_p_breaks_nonneg`（常数 c > Σφ_i ⇒ Ψ < 0）、`pointwise_max_control` | 无 |
| (5.49) 的 m 在 (hi,hi) 角 | `antitone_of_comp_left/right` → `corner_min` → `corner_min_on_grid` | f 单调（已证）、ᾱ 反单调（假设） |
| A_i 右端点和是下界 | `lsum_map_le_of_antitone`、`right_endpoint_instance` | F 递减（假设） |
| ρ_1ρ_2 ≥ ρ_1,lo ρ_2,lo ≥ 0 且 g − m ≥ 0 ⇒ 加权和非负 | `lsum_zipWith_nonneg` | 两列非负 |
| f 关于两个变量单调 | `f2_monotone_left` / `f2_monotone_right` | `pos` 单调、平方在非负上单调 |
| f 的两点凸性（Jensen 方向的两点内核） | `pos_convex` + `sq_convex_nonneg` → `f2_convex` | `amgm`（由 `0 ≤ (u−v)(u−v)` 得到） |
| **多点离散 Jensen（一元）** | `convex_scaled_of_convex` → `jensen_scaled` → `jensen_list` → `jensen_dir` | `Convex1 f`（两点凸性，作假设） |
| **多点离散 Jensen（f 的两点形式）** | `g1_convex` + `f2_eq_g1` → `f2_jensen_pair` | 权重非负、和为 1、长度相同 |
| **推论 LP 的方向（(5.44)）** | `wsum_le_wsum_of_pw` + `layerSum_swap` + `layerSum_antitone` + `lsum_zipWith_sub_telescope` → `cor_LP_dir` | 权重非负、`PwLe B (lev.map (cnt h))`、F 逐点不低于阶梯函数 |
| **Turán 尾界的方向（(5.42)–(5.43)）** | `one_le_inv` → `one_le_pow_of_one_le` → `turan_alpha_max_ge_half`；`turan_tail_dir` → `turan_tail_bound` | `α ≤ αmax`、`e ≥ N − α`（组合计数事实，作假设）、`1 ≤ 2θ`、`0 < t ≤ 1` |

`JensenDir` 的定义在第 8 节。它**带凸性假设**（`Convex1 f → …`）：最初的写法漏掉了这个假设，
对任意 `f` 都是假的（取 `f = −id` 即可），已补上，并加了一条变异测试专门盯它。

## 覆盖与不覆盖的边界

第 8 节里的 `FMonotoneLeft`、`FMonotoneRight`、`FConvex`、`Convex1`/`ConvexScaled`、`JensenDir`
现在**全部已证**（`f2_monotone_left`、`f2_monotone_right`、`f2_convex`、`convex_scaled_of_convex`、
`jensen_dir`）。

因此 (5.49) 里"Jensen 给出 e^{-2}∬g ≥ f(A_1,A_2)"这一步的**方向**已有离散影子：
`f2_jensen_pair` 说的是，对任意点列 `l : List (Rat × Rat)` 与非负权重 `w`（和为 1），
`f2 (Σ w·p.1) (Σ w·p.2) ≤ Σ w·f2 p.1 p.2`。

**仍不覆盖**的是把这句离散陈述接到论文那一步上的实分析胶水：
连续测度 `r dr/((r_{k+1}²−r_k²)/2)` 与 `e^{-2}dρ_1dρ_2` 换成有限点列、
ᾱ_k 的单调性、网格平均与积分的交换。这些都没有形式化。

连陈述都需要 Mathlib 的部分：周期盒上的库仑势与分布意义下的 Laplace、引理 F1 的势分解（含周期像）、
L²(∇) 上的 Cauchy–Schwarz 与内积换算、Stieltjes 分部积分与 layer cake 的连续版本、
Hales 球堆积与 Turán 尾界的连续版本、区间算术本身。

推论 LP 的**方向**（P ≥ B 逐点、权重非负 ⇒ 加权和比较；layer cake 的双重求和交换；相邻层差分的
离散分部求和）已在第 13 节证掉；不覆盖的是连续测度下的 layer cake 与 Stieltjes 分部积分本身。
Turán 尾界的**算术与单调性**已在第 14 节证掉；不覆盖的是组合计数事实“独立数 ≤ α 的 N 点图
至少有 N − α 条边”，它在 `turan_tail_bound` 里留作显式假设 `he`（理由见第 14 节注释）。

## 两条边界

1. 用 `Rat` 不是实数。证明只用到序、加法单调性与非负性，每一步在实数上同样成立，
   但 Lean 本身没有验证实数版本。
2. 这份文件不能替代第二读者。它锁死的是"符号或方向用反了"这一类错误。

## 验证结果

工具链：Lean 4.32.2（commit 35410a1f891b00c096849329e7e95da900f4c79d），只需 Lean 4 核心。

    lean formal/LOanalytic.lean        # exit 0，无错误、无警告
    python3 formal/verify_analytic.py  # 编译 + 公理检查 + 16 个变异测试（可用 LEAN=/path/to/lean 指定 lean）

`verify_analytic.out` 的要点：

    verify_analytic: PASS
    compile exit: 0        theorems with #print axioms: 41
    axioms used: Classical.choice, Quot.sound, propext      sorryAx: no
    mutation tests: 16/16 REJECTED

公理说明：`propext` / `Classical.choice` / `Quot.sound` 是 Lean 标准公理，核心库 `Rat` 的引理本身
就依赖它们；不是关于数学的额外假设。这与 `LOcert.lean` 的"零公理"不同。

十六个变异测试（改动后必须编译失败）：

1. `psi` 定义改成 `lmax l - lsum l` → 失败；
2. `corner_min` 的反单调假设改成单调 → 失败；
3. `psi_eq_zero_of_single` 去掉非负性的使用 → 失败；
4. `amgm` 的结论方向反转 → 失败；
5. `sq_convex_nonneg` 的结论方向反转 → 失败；
6. `ConvexScaled` 的结论方向反转 → 失败；
7. `Convex1` 的权重与点配错（`t·f y + (1−t)·f x`）→ 失败；
8. `jensen_scaled` 的结论方向反转 → 失败；
9. `JensenDir` 去掉凸性假设 → 失败；
10. `f2_jensen_pair` 的结论方向反转 → 失败；
11. `cor_LP_dir` 的结论方向反转 → 失败；
12. `ind` 指示函数方向反转（`x < t` 改成 `t < x`）→ 失败；
13. `lsum_zipWith_sub_telescope` 的差分方向反转 → 失败；
14. `turan_tail_dir` 的假设方向反转（`α ≤ αmax` 改成 `αmax ≤ α`）→ 失败；
15. `one_le_inv` 的结论方向反转（`1 ≤ t⁻¹` 改成 `t⁻¹ ≤ 1`）→ 失败；
16. `turan_alpha_max_ge_half` 去掉 `1 ≤ 2θ` 假设 → 失败。

## 与论文的关系

论文 §11（Reproducibility）引用这个文件；论文里"Lean 只覆盖有理记账"的说法仍然准确。
论文里用的措辞正是"方向逻辑的机检影子"，不能说成"解析链条已形式化"。
