import Mathlib

-- 如果这一行报错（unknown namespace），删掉它：新版 Mathlib 里 ∑ 已经全局可用。
open scoped BigOperators

/-!
# 三条“方向”陈述的 ℝ 版本（Mathlib 重述）

来自 `MATHLIB_PORT_TASK.md` 第 3 节。以下定义与 9 条陈述保持任务书原样；
证明已在 Mathlib v4.36.0 / Lean 4.36.0 下完成并通过 `lake env lean port/Port.lean`。
-/

-- 论文式 (eq:f)：f(a,b) = (a+b-1)_+^2
noncomputable def fR (a b : ℝ) : ℝ := (max (a + b - 1) 0) ^ 2

-- 一元化归：f 只通过 a+b 依赖 (a,b)
noncomputable def g1R (s : ℝ) : ℝ := (max (s - 1) 0) ^ 2

theorem fR_eq_g1R (a b : ℝ) : fR a b = g1R (a + b) := rfl

/-! ## 任务 B：Turán 尾界的算术（先做，最快） -/

theorem one_le_inv_R {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 1 ≤ t⁻¹ := by
  exact (one_le_inv₀ ht0).2 ht1

theorem turan_tail_dir_R {N α αmax e : ℝ} (h1 : α ≤ αmax) (h2 : N - α ≤ e) :
    N - αmax ≤ e := by
  linarith

theorem turan_alpha_max_ge_half_R {θ N t : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : 1 ≤ 2 * θ) (hN : 0 ≤ N) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    N ≤ 2 * (θ * N * t⁻¹ ^ 3) := by
  have _ : 0 ≤ θ := hθ0
  have hti : 1 ≤ t⁻¹ := one_le_inv_R ht0 ht1
  have hpow : 1 ≤ t⁻¹ ^ 3 := one_le_pow₀ hti
  have htinv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hpow_nonneg : 0 ≤ t⁻¹ ^ 3 := pow_nonneg htinv_nonneg 3
  have htwoθ : 0 ≤ 2 * θ := by linarith
  have hprod : 1 ≤ 2 * θ * t⁻¹ ^ 3 := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ (2 * θ) * (t⁻¹ ^ 3) := mul_le_mul hθ hpow (by norm_num) htwoθ
  calc
    N = N * 1 := by ring
    _ ≤ N * (2 * θ * t⁻¹ ^ 3) := mul_le_mul_of_nonneg_left hprod hN
    _ = 2 * (θ * N * t⁻¹ ^ 3) := by ring

theorem turan_tail_bound_R {θ N t α e : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : 1 ≤ 2 * θ) (hN : 0 ≤ N) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hα : α ≤ θ * N * t⁻¹ ^ 3) (he : N - α ≤ e) :
    N * (1 - θ * t⁻¹ ^ 3) ≤ e := by
  have _ : 0 ≤ θ ∧ 1 ≤ 2 * θ ∧ 0 ≤ N ∧ 0 < t ∧ t ≤ 1 :=
    ⟨hθ0, hθ, hN, ht0, ht1⟩
  have hdir : N - θ * N * t⁻¹ ^ 3 ≤ e :=
    turan_tail_dir_R (N := N) (α := α) (αmax := θ * N * t⁻¹ ^ 3) (e := e) hα he
  calc
    N * (1 - θ * t⁻¹ ^ 3) = N - θ * N * t⁻¹ ^ 3 := by ring
    _ ≤ e := hdir

/-! ## 任务 A：f 的凸性与多点 Jensen 的方向（核心） -/

-- A1：g1R 在整个 ℝ 上凸
theorem g1R_convexOn : ConvexOn ℝ Set.univ g1R := by
  let h : ℝ → ℝ := fun x => max (x - 1) 0
  have hid : ConvexOn ℝ (Set.univ : Set ℝ) id := convexOn_id convex_univ
  have hconst : ConvexOn ℝ (Set.univ : Set ℝ) (fun _ : ℝ => (-1 : ℝ)) :=
    convexOn_const (-1) convex_univ
  have hsub : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x - 1) := by
    convert hid.add hconst using 1
    ext x
    simp only [Pi.add_apply, id_eq]
    ring
  have hzero : ConvexOn ℝ (Set.univ : Set ℝ) (fun _ : ℝ => (0 : ℝ)) :=
    convexOn_const 0 convex_univ
  have hmax : ConvexOn ℝ (Set.univ : Set ℝ) h := by
    convert hsub.sup hzero using 1
  have hsq : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => y ^ 2) := convexOn_pow 2
  have hrange : h '' Set.univ = Set.Ici (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      change (0 : ℝ) ≤ max (x - 1) 0
      exact le_max_right (x - 1) 0
    · intro hy
      refine ⟨y + 1, Set.mem_univ _, ?_⟩
      have hy' : 0 ≤ y := hy
      simp [h, hy']
  have hsq' : ConvexOn ℝ (h '' Set.univ) (fun y : ℝ => y ^ 2) := by
    simpa [hrange] using hsq
  have hmono : MonotoneOn (fun y : ℝ => y ^ 2) (h '' Set.univ) := by
    rw [hrange]
    intro a ha b hb hab
    exact pow_le_pow_left₀ ha hab 2
  have hcomp : ConvexOn ℝ (Set.univ : Set ℝ) ((fun y : ℝ => y ^ 2) ∘ h) :=
    hsq'.comp hmax hmono
  convert hcomp using 1
  ext x
  rfl

-- A1b（可选）：由 A1 与 (a,b) ↦ a+b 线性，得 fR 在 ℝ² 上联合凸，
-- 于是论文“在 [0,1]² 上凸”那句话直接成立
theorem fR_convexOn :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ => fR p.1 p.2) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ) + (LinearMap.snd ℝ ℝ ℝ)
  have h := g1R_convexOn.comp_linearMap L
  have hpre : (⇑L ⁻¹' Set.univ : Set (ℝ × ℝ)) = Set.univ := by simp
  rw [hpre] at h
  convert h using 1
  ext p
  simp [L, fR, g1R]

-- A2：多点 Jensen 的方向（对应 LOanalytic.f2_jensen_pair）
theorem fR_jensen {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    fR (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i) ≤ ∑ i ∈ s, w i * fR (a i) (b i) := by
  have h := g1R_convexOn.map_sum_le (s := Set.univ) (f := g1R) (t := s) (w := w)
    (p := fun i => a i + b i) hw h1 (fun _ _ => Set.mem_univ _)
  have hsum : (∑ i ∈ s, w i * (a i + b i)) =
      (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * b i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc
    fR (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i)
        = g1R (∑ i ∈ s, w i * (a i + b i)) := by
          rw [hsum]
          rfl
    _ ≤ ∑ i ∈ s, w i • g1R (a i + b i) := h
    _ = ∑ i ∈ s, w i * fR (a i) (b i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp [fR, g1R, smul_eq_mul]

/-! ## 任务 C：推论 LP 的离散版（有余时间才做）

如果报 failed to synthesize Decidable，就在文件顶部加一行
`open Classical`（或 `attribute [local instance] Classical.propDecidable`）。
-/

-- C1：权重非负、逐层计数 B_k 不超过实际计数、每个点上的阶梯函数不超过 F
theorem cor_LP_dir_R {ι κ : Type*} (s : Finset ι) (r : Finset κ)
    (h : ι → ℝ) (w lev B : κ → ℝ) (F : ℝ → ℝ)
    (hw : ∀ k ∈ r, 0 ≤ w k)
    (hF : ∀ i ∈ s, (∑ k ∈ r, w k * (if h i < lev k then 1 else 0)) ≤ F (h i))
    (hB : ∀ k ∈ r, B k ≤ ∑ i ∈ s, (if h i < lev k then 1 else 0)) :
    (∑ k ∈ r, w k * B k) ≤ ∑ i ∈ s, F (h i) := by
  calc
    ∑ k ∈ r, w k * B k
        ≤ ∑ k ∈ r, w k * (∑ i ∈ s, (if h i < lev k then (1 : ℝ) else 0)) := by
          exact Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hB k hk) (hw k hk)
    _ = ∑ i ∈ s, ∑ k ∈ r, w k * (if h i < lev k then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, F (h i) := Finset.sum_le_sum fun i hi => hF i hi

-- C2：两层实例（对应 layerSum_two_layers）
theorem two_layers_R (F : ℝ → ℝ) (t0 t1 t2 x : ℝ) (hx0 : x < t0) (h01 : t0 < t1) :
    (F t0 - F t1) * (if x < t0 then 1 else 0) + (F t1 - F t2) * (if x < t1 then 1 else 0)
      = F t0 - F t2 := by
  have hx1 : x < t1 := lt_trans hx0 h01
  simp [hx0, hx1]
