# Mathlib port of three directional statements

`Port.lean` re-proves, over the reals and with Mathlib, three of the directional
statements used in the paper "A certified decrement below the ion-sphere value for the
uniform electron gas". It is a new proof of these statements, written to a specification
prepared by the author; it is **not** a verification of the arguments of the paper.

## What is proved

| declaration | statement |
|---|---|
| `one_le_inv_R` | `0 < t`, `t <= 1` imply `1 <= t^-1` |
| `turan_tail_dir_R` | `alpha <= alpha_max`, `N - alpha <= e` imply `N - alpha_max <= e` |
| `turan_alpha_max_ge_half_R` | `1 <= 2 theta`, `0 <= N`, `0 < t <= 1` imply `N <= 2 (theta N t^-3)` |
| `turan_tail_bound_R` | with `alpha <= theta N t^-3` and `N - alpha <= e`: `N (1 - theta t^-3) <= e` |
| `g1R_convexOn` | `s -> (max (s - 1) 0)^2` is convex on the reals |
| `fR_convexOn` | `(a, b) -> (max (a + b - 1) 0)^2` is jointly convex on the plane |
| `fR_jensen` | finite-sum Jensen for `fR` with non-negative weights summing to `1` |
| `cor_LP_dir_R` | discrete layer-cake direction of the corollary LP step |
| `two_layers_R` | two-layer instance of the layer sum |
| `fR_eq_g1R` | `fR a b = g1R (a + b)` |

## What is not covered

- the graph-theoretic fact used in Proposition 5.1 (a graph on `N` vertices with
  independence number at most `alpha` has at least `N - alpha` edges when
  `N <= 2 alpha`) and Hales' bound enter as the hypotheses `he` and
  `halpha`;
- `turan_alpha_max_ge_half_R` and `turan_tail_bound_R` assume
  `t <= 1`, the range in which Proposition 5.1 is stated; the paper also uses the
  same argument for `t <= (2 theta)^(1/3) = 1.139850441903199`, which is not covered here;
- the Jensen step of Theorem J is an integral over a continuous scale variable, while
  `fR_jensen` is a finite sum;
- the layer cake of the corollary LP step is used in its Stieltjes form, while
  `cor_LP_dir_R` is the discrete version;
- the interval arithmetic, Theorem F, the scale-space identity and the two-point bound are
  not formalized.

## Checking

Environment: Lean 4.36.0 with Mathlib 4.36.0 (see `lean-toolchain`,
`versions.txt`).

    lake env lean Port.lean

`logs/final_check.txt` records exit code 0 with no output and no warnings;
`logs/axioms.txt` records that all ten declarations depend only on
`propext`, `Classical.choice` and `Quot.sound`;
`logs/mutation.out` records that reversing the Jensen inequality makes the file
fail to compile. The logs were produced in a directory layout in which the file was at
`port/Port.lean`.

The proofs were written with the assistance of a large language model.

---

本目录是论文 Reproducibility 一节引用的 Mathlib 重述: 把三条"方向"陈述搬到实数上重证.
它是对这几条陈述的新写证明, 不是对论文论证的验证; 覆盖与不覆盖的范围见上.
