/-
  LOanalytic.lean --- 解析链条中"方向逻辑"的形式化
  Lean 4.32.2 核心库（Init/Std），类型 Rat，无 Mathlib，无 sorry。

  覆盖（论文三处高危中的方向逻辑）：
    A. 定理 F：Ψ = Σφ_i − max_i φ_i ≥ 0；只有一项非零时 Ψ = 0
       （即 supp Ψ ⊂ {n ≥ 2} 的组合核心）。
    B. 把 p 当成常数会破坏 Ψ ≥ 0（讲义初稿的错误写法，这里被机器反驳）。
    C. 定理 J 式 (5.49)：g 关于两个变量反单调 ⇒ 网格最小值在 (hi,hi) 角。
    D. 右端点 Riemann 和是下界：采样点右移时，递减函数值之和不增。
    E. (5.49) 中 "ρ_1ρ_2 ≥ ρ_1,lo ρ_2,lo ≥ 0 且 g − m ≥ 0 ⇒ 加权和非负" 的离散影子。
    F. f(a,b) = (a+b−1)_+² 关于两个变量的单调性与两点凸性（第 9、10 节）。
    G. 多点离散 Jensen：一元凸函数的缩放形式、权重和为 1 的形式，
       以及 f 的两点形式（对应 (5.49) 里 e^{-2}∬ g ≥ f(A_1,A_2)）（第 11、12 节）。

  不覆盖（见第 8 节）：
    周期盒与库仑势、分布意义下的 Laplace、Stieltjes 分部积分、
    L²(∇) 上的 Cauchy–Schwarz、Turán–Hales 尾界、区间算术本身。

  说明：这里用 Rat 而不是实数。证明只用到序、加法单调性与非负性，
  所以每一步在实数上同样成立；但 Lean 本身没有验证实数版本。
-/

set_option linter.unusedVariables false

namespace LOanalytic

/-! ## 0. 有限求和与最大值 -/

/-- 列表求和（核心库没有 `Finset.sum`）。 -/
def lsum : List Rat → Rat
  | [] => 0
  | a :: l => a + lsum l

/-- 二元最大值（自己定义，避开 `maxOfLe` 的展开）。 -/
def rmax (a b : Rat) : Rat := if a ≤ b then b else a

/-- 列表最大值，空表取 0。 -/
def lmax : List Rat → Rat
  | [] => 0
  | a :: l => rmax a (lmax l)

/-- Ψ = Σ − max，对应论文 Ψ = Σ_i φ_i − max_i φ_i(y)。 -/
def psi (l : List Rat) : Rat := lsum l - lmax l

/-! ## 1. `rmax` 的基本性质 -/

theorem le_rmax_left (a b : Rat) : a ≤ rmax a b := by
  unfold rmax
  split
  · next h => exact h
  · next _ => exact Rat.le_refl

theorem le_rmax_right (a b : Rat) : b ≤ rmax a b := by
  unfold rmax
  split
  · next _ => exact Rat.le_refl
  · next h =>
    have ht : a ≤ b ∨ b ≤ a := Rat.le_total
    cases ht with
    | inl h' => exact absurd h' h
    | inr h' => exact h'

theorem rmax_le (a b c : Rat) (ha : a ≤ c) (hb : b ≤ c) : rmax a b ≤ c := by
  unfold rmax
  split
  · next _ => exact hb
  · next _ => exact ha

/-! ## 2. 加法与序的辅助引理 -/

theorem le_add_of_nonneg_right (a s : Rat) (hs : 0 ≤ s) : a ≤ a + s := by
  have h1 : 0 + a ≤ s + a := (Rat.add_le_add_right (c := a)).mpr hs
  rw [Rat.zero_add] at h1
  have h2 : s + a = a + s := Rat.add_comm s a
  rw [h2] at h1
  exact h1

theorem le_add_of_nonneg_left (a s : Rat) (ha : 0 ≤ a) : s ≤ a + s := by
  have h1 : s + 0 ≤ s + a := (Rat.add_le_add_left (c := s)).mpr ha
  rw [Rat.add_zero] at h1
  have h2 : s + a = a + s := Rat.add_comm s a
  rw [h2] at h1
  exact h1

/-! ## 3. 定理 F 的符号与支集 -/

theorem lsum_nonneg : ∀ {l : List Rat}, (∀ a ∈ l, 0 ≤ a) → 0 ≤ lsum l
  | [], _ => Rat.le_refl
  | a :: l, h => by
    have ha : 0 ≤ a := h a (List.mem_cons.mpr (Or.inl rfl))
    have hl : 0 ≤ lsum l := lsum_nonneg (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
    show 0 ≤ a + lsum l
    exact Rat.add_nonneg ha hl

theorem lsum_of_all_zero : ∀ {l : List Rat}, (∀ a ∈ l, a = 0) → lsum l = 0
  | [], _ => rfl
  | a :: l, h => by
    have ha : a = 0 := h a (List.mem_cons.mpr (Or.inl rfl))
    have hl : lsum l = 0 := lsum_of_all_zero (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
    show a + lsum l = 0
    rw [ha, hl, Rat.zero_add]

theorem lmax_of_all_zero : ∀ {l : List Rat}, (∀ a ∈ l, a = 0) → lmax l = 0
  | [], _ => rfl
  | a :: l, h => by
    have ha : a = 0 := h a (List.mem_cons.mpr (Or.inl rfl))
    have hl : lmax l = 0 := lmax_of_all_zero (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
    show rmax a (lmax l) = 0
    rw [ha, hl]
    unfold rmax
    split
    · next _ => rfl
    · next _ => rfl

/-- 每一项非负时，列表最大值不超过列表和。 -/
theorem lmax_le_lsum : ∀ {l : List Rat}, (∀ a ∈ l, 0 ≤ a) → lmax l ≤ lsum l
  | [], _ => Rat.le_refl
  | a :: l, h => by
    have ha : 0 ≤ a := h a (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ b ∈ l, 0 ≤ b := fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
    have hl : 0 ≤ lsum l := lsum_nonneg hrest
    have ih : lmax l ≤ lsum l := lmax_le_lsum hrest
    show rmax a (lmax l) ≤ a + lsum l
    have h1 : rmax a (lmax l) ≤ rmax a (lsum l) :=
      rmax_le a (lmax l) (rmax a (lsum l))
        (le_rmax_left a (lsum l))
        (Rat.le_trans ih (le_rmax_right a (lsum l)))
    have h2 : rmax a (lsum l) ≤ a + lsum l :=
      rmax_le a (lsum l) (a + lsum l)
        (le_add_of_nonneg_right a (lsum l) hl)
        (le_add_of_nonneg_left a (lsum l) ha)
    exact Rat.le_trans h1 h2

/-- **定理 F 的符号条件**：每一项非负时 Ψ = Σ − max ≥ 0。 -/
theorem psi_nonneg {l : List Rat} (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ psi l := by
  unfold psi
  exact (Rat.le_iff_sub_nonneg (lmax l) (lsum l)).mp (lmax_le_lsum h)

/-- **定理 F 的支集条件**：只有一项可能非零时 Ψ = 0。
    论文里 supp Ψ ⊂ {n ≥ 2} 的组合核心就在这里：
    若 y 只被一个离子球盖住，则其余 φ_i(y) 全为 0，于是 Ψ(y) = 0。 -/
theorem psi_eq_zero_of_single (a : Rat) (rest : List Rat) (ha : 0 ≤ a)
    (h : ∀ b ∈ rest, b = 0) : psi (a :: rest) = 0 := by
  unfold psi
  have h1 : lsum (a :: rest) = a := by
    show a + lsum rest = a
    rw [lsum_of_all_zero h, Rat.add_zero]
  have h2 : lmax (a :: rest) = a := by
    show rmax a (lmax rest) = a
    rw [lmax_of_all_zero h]
    unfold rmax
    split
    · next hle => exact (Rat.le_antisymm hle ha).symm
    · next _ => rfl
  rw [h1, h2, Rat.sub_self]

/-- 自证的 `mem_map` 消去（不依赖核心库 `List.mem_map` 的合取顺序）。 -/
theorem mem_map_elim {X : Type} (φ : List (X → Rat)) (x : X) {a : Rat}
    (ha : a ∈ φ.map (fun g => g x)) : ∃ f, f ∈ φ ∧ f x = a := by
  induction φ with
  | nil => nomatch ha
  | cons g rest ih =>
    cases List.mem_cons.mp ha with
    | inl h => exact ⟨g, List.mem_cons.mpr (Or.inl rfl), h.symm⟩
    | inr h =>
      cases ih h with
      | intro f hf => exact ⟨f, List.mem_cons.mpr (Or.inr hf.1), hf.2⟩

/-- 逐点版本：φ 是函数族，x 是空间点。 -/
def psiFn {X : Type} (φ : List (X → Rat)) (x : X) : Rat := psi (φ.map (fun f => f x))

theorem psiFn_nonneg {X : Type} (φ : List (X → Rat)) (x : X)
    (h : ∀ f ∈ φ, 0 ≤ f x) : 0 ≤ psiFn φ x := by
  unfold psiFn
  apply psi_nonneg
  intro a ha
  cases mem_map_elim φ x ha with
  | intro f hf => rw [← hf.2]; exact h f hf.1

theorem psiFn_eq_zero_of_single {X : Type} (f : X → Rat) (rest : List (X → Rat)) (x : X)
    (hf : 0 ≤ f x) (h : ∀ g ∈ rest, g x = 0) : psiFn (f :: rest) x = 0 := by
  unfold psiFn
  apply psi_eq_zero_of_single (f x) (rest.map (fun g => g x)) hf
  intro b hb
  cases mem_map_elim rest x hb with
  | intro g hg => rw [← hg.2]; exact h g hg.1

/-! ## 4. 把 p 当成常数会被反驳 -/

/-- 论文里 p(y) = max_i φ_i(y) 是逐点最大。若把它换成常数 c，
    只要 c 超过该点的 Σφ_i，Ψ 就变成负的。 -/
theorem constant_p_breaks_nonneg {a c : Rat} (h : a < c) : lsum [a] - c < 0 := by
  have h1 : lsum [a] = a := by
    show a + lsum [] = a
    exact Rat.add_zero a
  rw [h1]
  exact (Rat.sub_lt_iff (a := a) (b := 0) (c := c)).mpr (by rw [Rat.zero_add]; exact h)

/-- 函数族写法：与上面同一个反例。 -/
theorem constant_p_breaks_nonneg_fn {X : Type} (f : X → Rat) (x : X) (c : Rat)
    (h : f x < c) : lsum [f x] - c < 0 :=
  constant_p_breaks_nonneg h

/-- 对照：按论文的逐点最大定义，只要每项非负就有 Ψ ≥ 0。 -/
theorem pointwise_max_control {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ psi [a, b] := by
  apply psi_nonneg
  intro x hx
  cases List.mem_cons.mp hx with
  | inl h => rw [h]; exact ha
  | inr h =>
    cases List.mem_cons.mp h with
    | inl h' => rw [h']; exact hb
    | inr h' => nomatch h'

/-! ## 5. 定理 J 式 (5.49)：角点最小 -/

/-- f 关于第一个变量单调、α 反单调 ⇒ f(α ρ1, ·) 关于 ρ1 反单调。 -/
theorem antitone_of_comp_left {f : Rat → Rat → Rat} {α : Rat → Rat}
    (hf : ∀ a a' b, a ≤ a' → f a b ≤ f a' b)
    (hα : ∀ ρ ρ', ρ ≤ ρ' → α ρ' ≤ α ρ) :
    ∀ ρ1 ρ1' ρ2, ρ1 ≤ ρ1' → f (α ρ1') (α ρ2) ≤ f (α ρ1) (α ρ2) :=
  fun ρ1 ρ1' ρ2 h => hf (α ρ1') (α ρ1) (α ρ2) (hα ρ1 ρ1' h)

/-- 同上，第二个变量。 -/
theorem antitone_of_comp_right {f : Rat → Rat → Rat} {α : Rat → Rat}
    (hf : ∀ a b b', b ≤ b' → f a b ≤ f a b')
    (hα : ∀ ρ ρ', ρ ≤ ρ' → α ρ' ≤ α ρ) :
    ∀ ρ1 ρ2 ρ2', ρ2 ≤ ρ2' → f (α ρ1) (α ρ2') ≤ f (α ρ1) (α ρ2) :=
  fun ρ1 ρ2 ρ2' h => hf (α ρ1) (α ρ2') (α ρ2) (hα ρ2 ρ2' h)

/-- **角点最小**：g 关于两个变量都反单调时，g(hi, hi') 不超过任一格点上的值。
    这就是 (5.49) 里 "m 取在 (hi,hi) 角" 的方向依据。 -/
theorem corner_min {g : Rat → Rat → Rat}
    (h1 : ∀ a a' b, a ≤ a' → g a' b ≤ g a b)
    (h2 : ∀ a b b', b ≤ b' → g a b' ≤ g a b)
    {a hi b hi' : Rat} (ha : a ≤ hi) (hb : b ≤ hi') :
    g hi hi' ≤ g a b :=
  Rat.le_trans (h1 a hi hi' ha) (h2 a b hi' hb)

/-- 网格版本：整张 (ρ_1, ρ_2) 格子上的最小值在 (hi,hi) 角。 -/
theorem corner_min_on_grid {g : Rat → Rat → Rat}
    (h1 : ∀ a a' b, a ≤ a' → g a' b ≤ g a b)
    (h2 : ∀ a b b', b ≤ b' → g a b' ≤ g a b)
    (grid : List (Rat × Rat)) (hi hi' : Rat)
    (hlo : ∀ p ∈ grid, p.1 ≤ hi ∧ p.2 ≤ hi') :
    ∀ p ∈ grid, g hi hi' ≤ g p.1 p.2 :=
  fun p hp => corner_min h1 h2 (hlo p hp).1 (hlo p hp).2

/-! ## 6. 右端点 Riemann 和是下界 -/

/-- 逐点比较。 -/
def PwLe : List Rat → List Rat → Prop
  | [], [] => True
  | a :: l1, b :: l2 => a ≤ b ∧ PwLe l1 l2
  | _, _ => False

theorem lsum_le_lsum_of_pw : ∀ {l1 l2 : List Rat}, PwLe l1 l2 → lsum l1 ≤ lsum l2
  | [], [], _ => Rat.le_refl
  | a :: l1, b :: l2, h => by
    have h1 : a ≤ b := h.1
    have h2 : lsum l1 ≤ lsum l2 := lsum_le_lsum_of_pw h.2
    show a + lsum l1 ≤ b + lsum l2
    have ha : a + lsum l1 ≤ b + lsum l1 := (Rat.add_le_add_right (c := lsum l1)).mpr h1
    have hb : b + lsum l1 ≤ b + lsum l2 := (Rat.add_le_add_left (c := b)).mpr h2
    exact Rat.le_trans ha hb
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem pw_map_antitone {h : Rat → Rat} (hh : ∀ a b, a ≤ b → h b ≤ h a) :
    ∀ {l1 l2 : List Rat}, PwLe l1 l2 → PwLe (l2.map h) (l1.map h)
  | [], [], _ => trivial
  | a :: l1, b :: l2, hp => ⟨hh a b hp.1, pw_map_antitone hh hp.2⟩
  | [], _ :: _, hp => nomatch hp
  | _ :: _, [], hp => nomatch hp

/-- **右端点和是下界**：采样点整体右移（逐点变大）时，递减函数的值之和不会增加。
    论文里 A_i 取右端点 Riemann 和、因而给出格子上平均的下界，用的就是这一步。 -/
theorem lsum_map_le_of_antitone {h : Rat → Rat} (hh : ∀ a b, a ≤ b → h b ≤ h a)
    {l1 l2 : List Rat} (hpw : PwLe l1 l2) :
    lsum (l2.map h) ≤ lsum (l1.map h) :=
  lsum_le_lsum_of_pw (pw_map_antitone hh hpw)

/-- 等距网格的实例：三点网格 [x0,x1,x2] 右移成 [x1,x2,x3]。 -/
theorem right_endpoint_instance {h : Rat → Rat} (hh : ∀ a b, a ≤ b → h b ≤ h a)
    (x0 x1 x2 x3 : Rat) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) :
    lsum ([x1, x2, x3].map h) ≤ lsum ([x0, x1, x2].map h) :=
  lsum_map_le_of_antitone hh ⟨h01, h12, h23, trivial⟩

/-! ## 7. (5.49) 的非负性一步 -/

/-- 两列都非负时，逐项乘积之和非负。
    对应 (5.49) 中 ρ_1ρ_2 ≥ ρ_1,lo ρ_2,lo ≥ 0 且 g − m ≥ 0 时
    ∫∫ρ_1ρ_2 (g − m) ≥ 0 这一步。 -/
theorem lsum_zipWith_nonneg : ∀ (w g : List Rat),
    (∀ a ∈ w, 0 ≤ a) → (∀ b ∈ g, 0 ≤ b) →
    0 ≤ lsum (List.zipWith (fun a b => a * b) w g)
  | [], _, _, _ => Rat.le_refl
  | _ :: _, [], _, _ => Rat.le_refl
  | a :: w, b :: g, hw, hg => by
    have ha : 0 ≤ a := hw a (List.mem_cons.mpr (Or.inl rfl))
    have hb : 0 ≤ b := hg b (List.mem_cons.mpr (Or.inl rfl))
    have hab : 0 ≤ a * b := Rat.mul_nonneg ha hb
    have hw' : ∀ x ∈ w, 0 ≤ x := fun x hx => hw x (List.mem_cons.mpr (Or.inr hx))
    have hg' : ∀ x ∈ g, 0 ≤ x := fun x hx => hg x (List.mem_cons.mpr (Or.inr hx))
    have hrest : 0 ≤ lsum (List.zipWith (fun x y => x * y) w g) :=
      lsum_zipWith_nonneg w g hw' hg'
    show 0 ≤ a * b + lsum (List.zipWith (fun x y => x * y) w g)
    exact Rat.add_nonneg hab hrest

/-! ## 8. 两点函数 f 与待证命题

`pos` / `f2` 是论文里 f(a,b) = (a+b−1)_+² 的定义；下面的 `def ... : Prop` 把尚未形式化的
步骤写成精确命题。`FMonotoneLeft` / `FMonotoneRight` 由第 9 节证出，`FConvex` 由第 10 节证出，
`Convex1` / `ConvexScaled` / `JensenDir` 由第 11 节证出。 -/

/-- 论文里的两点函数 f(a,b) = (a+b−1)_+²。 -/
def pos (x : Rat) : Rat := rmax x 0

def f2 (a b : Rat) : Rat := pos (a + b - 1) * pos (a + b - 1)

/-- f 关于第一个变量单调（已由第 9 节的 `f2_monotone_left` 证出）。 -/
def FMonotoneLeft : Prop := ∀ a a' b, a ≤ a' → f2 a b ≤ f2 a' b

/-- f 关于第二个变量单调（已由第 9 节的 `f2_monotone_right` 证出）。 -/
def FMonotoneRight : Prop := ∀ a b b', b ≤ b' → f2 a b ≤ f2 a b'

/-- f 的联合凸性——已由第 10 节的 `f2_convex` 证出（两点形式）。 -/
def FConvex : Prop := ∀ a b a' b' t, 0 ≤ t → t ≤ 1 →
    f2 (t * a + (1 - t) * a') (t * b + (1 - t) * b') ≤
      t * f2 a b + (1 - t) * f2 a' b'

/-- 一元函数的两点凸性（标准的 `t ∈ [0,1]` 形式）。 -/
def Convex1 (f : Rat → Rat) : Prop :=
  ∀ x y t : Rat, 0 ≤ t → t ≤ 1 →
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

/-- 两点凸性的缩放形式（去掉归一化，`t = a/(a+b)`）。 -/
def ConvexScaled (f : Rat → Rat) : Prop :=
  ∀ x y a b : Rat, 0 ≤ a → 0 ≤ b → a + b ≠ 0 →
    (a + b) * f ((a * x + b * y) / (a + b)) ≤ a * f x + b * f y

/-- **多点离散 Jensen 的方向**（已由第 11 节的 `jensen_dir` 证出）：
    若 `f` 凸，则 `f` 在重心处的值不超过加权平均。
    最初的写法漏掉了凸性假设，对任意 `f` 都是假的；这里已补上。 -/
def JensenDir (f : Rat → Rat) : Prop :=
  Convex1 f → ∀ (l w : List Rat), l.length = w.length → (∀ t ∈ w, 0 ≤ t) → lsum w = 1 →
    f (lsum (List.zipWith (fun t y => t * y) w l)) ≤
      lsum (List.zipWith (fun t y => t * f y) w l)

/-! ### 连陈述都需要 Mathlib 的部分
    * 周期盒 Λ 上的库仑势 V 与分布意义下的 −ΔV = 4π(Σδ − ρ_0)
    * 引理 F1 的势分解 V = W̃ + Σφ_i（含周期像）
    * L²(∇) 上的 Cauchy–Schwarz 与 ⟨∇Φ, ∇W̃⟩ = 4πρ_0∫(W̃+Ψ)(n−1)
    * Stieltjes 分部积分 Σ F(h_ij) = ∫F dP = ∫P(−F′)dt
    * Turán–Hales 尾界（需要图论与球堆积）
    * 区间算术本身（Python 手写，不在 Lean 里）
-/

/-! ## 9. f 的单调性、`pos` 的凸性、平方非负（已证）

本节证掉第 8 节里的 `FMonotoneLeft` / `FMonotoneRight`，并给出 `pos` 的凸性与 `0 ≤ a * a`。
第 10 节在此基础上证平方的凸性。 -/

theorem add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

theorem nonneg_one_sub {t : Rat} (h : t ≤ 1) : 0 ≤ 1 - t :=
  (Rat.le_iff_sub_nonneg t 1).mp h

theorem pos_nonneg (x : Rat) : 0 ≤ pos x := le_rmax_right x 0

theorem pos_monotone {x y : Rat} (h : x ≤ y) : pos x ≤ pos y :=
  rmax_le x 0 (pos y) (Rat.le_trans h (le_rmax_left y 0)) (le_rmax_right y 0)

/-- 非负区间上平方单调。 -/
theorem sq_monotone_nonneg {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hxy hx)
    (Rat.mul_le_mul_of_nonneg_left hxy (Rat.le_trans hx hxy))

/-- 平方非负：`0 ≤ a * a`（对任意 a，包括负的）。 -/
theorem mul_self_nonneg (a : Rat) : 0 ≤ a * a := by
  have ht : (0 : Rat) ≤ a ∨ a ≤ 0 := Rat.le_total
  cases ht with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ 0 - a := (Rat.le_iff_sub_nonneg a 0).mp h
    have h2 : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
    rw [h2] at h1
    have h3 : 0 ≤ (-a) * (-a) := Rat.mul_nonneg h1 h1
    have h4 : (-a) * (-a) = a * a := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [h4] at h3
    exact h3

/-- `pos` 是凸的：这是 f 凸性的第一步（max 与恒等函数都是凸的）。 -/
theorem pos_convex {x y t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pos (t * x + (1 - t) * y) ≤ t * pos x + (1 - t) * pos y := by
  show rmax (t * x + (1 - t) * y) 0 ≤ t * rmax x 0 + (1 - t) * rmax y 0
  apply rmax_le
  · have hx : x ≤ rmax x 0 := le_rmax_left x 0
    have hy : y ≤ rmax y 0 := le_rmax_left y 0
    have h1 : t * x ≤ t * rmax x 0 := Rat.mul_le_mul_of_nonneg_left hx ht0
    have h2 : (1 - t) * y ≤ (1 - t) * rmax y 0 :=
      Rat.mul_le_mul_of_nonneg_left hy (nonneg_one_sub ht1)
    exact add_le_add h1 h2
  · exact Rat.add_nonneg (Rat.mul_nonneg ht0 (le_rmax_right x 0))
      (Rat.mul_nonneg (nonneg_one_sub ht1) (le_rmax_right y 0))

/-- **f 关于第一个变量单调**（证掉 `FMonotoneLeft`）。 -/
theorem f2_monotone_left : FMonotoneLeft := by
  intro a a' b h
  show pos (a + b - 1) * pos (a + b - 1) ≤ pos (a' + b - 1) * pos (a' + b - 1)
  have h1 : a + b - 1 ≤ a' + b - 1 := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
    exact (Rat.add_le_add_right (c := b + -1)).mpr h
  exact sq_monotone_nonneg (pos_nonneg _) (pos_monotone h1)

/-- **f 关于第二个变量单调**（证掉 `FMonotoneRight`）。 -/
theorem f2_monotone_right : FMonotoneRight := by
  intro a b b' h
  show pos (a + b - 1) * pos (a + b - 1) ≤ pos (a + b' - 1) * pos (a + b' - 1)
  have h2 : b + -1 ≤ b' + -1 := (Rat.add_le_add_right (c := -1)).mpr h
  have h1 : a + b - 1 ≤ a + b' - 1 := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
    exact (Rat.add_le_add_left (c := a)).mpr h2
  exact sq_monotone_nonneg (pos_nonneg _) (pos_monotone h1)

/-! ### 后面要用的代数引理 -/

theorem sq_add (x y : Rat) : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
  rw [Rat.add_mul x y (x + y), Rat.mul_add x x y, Rat.mul_add y x y]
  rw [← Rat.add_assoc (x * x + x * y) (y * x) (y * y)]

theorem mul_mul_mul (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a b (c * d), ← Rat.mul_assoc b c d, Rat.mul_comm b c,
      Rat.mul_assoc c b d, ← Rat.mul_assoc a c (b * d)]

theorem add_one_sub (t : Rat) : t + (1 - t) = 1 := by
  rw [Rat.sub_eq_add_neg, Rat.add_left_comm t 1 (-t), Rat.add_neg_cancel, Rat.add_zero]

theorem one_sub_add (t : Rat) : (1 - t) + t = 1 := by
  rw [Rat.add_comm, add_one_sub]

/-! ## 10. 平方的凸性与 f 的两点凸性（已证）

本节证掉第 8 节的 `FConvex`：f(a,b) = (a+b−1)_+² 的两点凸性。
路线：AM-GM（由 `0 ≤ (u−v)(u−v)` 得到）→ 非负平方的凸性 → 复合 `pos` 的凸性。 -/

/-- 四项加法重排：`(A + B) + (C + D) = (A + C) + (B + D)`。 -/
theorem add_swap_mid (A B C D : Rat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Rat.add_assoc A B (C + D), Rat.add_left_comm B C D, ← Rat.add_assoc A C (B + D)]

/-- AM-GM 的加法形式：`u*v + v*u ≤ u*u + v*v`，由 `0 ≤ (u−v)(u−v)` 得到。 -/
theorem amgm (u v : Rat) : u * v + v * u ≤ u * u + v * v := by
  have h : 0 ≤ (u - v) * (u - v) := mul_self_nonneg (u - v)
  have hid : (u - v) * (u - v) = (u * u + v * v) - (u * v + v * u) := by
    rw [Rat.sub_eq_add_neg u v]
    rw [sq_add u (-v)]
    rw [Rat.mul_neg u v, Rat.neg_mul v u]
    rw [Rat.neg_mul v (-v), Rat.mul_neg v v, Rat.neg_neg (v * v)]
    rw [Rat.sub_eq_add_neg (u * u + v * v) (u * v + v * u), Rat.neg_add]
    rw [Rat.add_assoc (u * u + -(u * v)) (-(v * u)) (v * v)]
    rw [Rat.add_comm (-(v * u)) (v * v)]
    rw [Rat.add_assoc (u * u) (-(u * v)) (v * v + -(v * u))]
    rw [Rat.add_left_comm (-(u * v)) (v * v) (-(v * u))]
    rw [← Rat.add_assoc (u * u) (v * v) (-(u * v) + -(v * u))]
  rw [hid] at h
  exact (Rat.le_iff_sub_nonneg (u * v + v * u) (u * u + v * v)).mpr h

/-- 平方在 `t ∈ [0,1]` 上的凸性：
    `(t u + (1−t) v)² ≤ t u² + (1−t) v²`（对任意 u, v，不需要非负性）。 -/
theorem sq_convex_nonneg {t u v : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * u + (1 - t) * v) * (t * u + (1 - t) * v) ≤ t * (u * u) + (1 - t) * (v * v) := by
  have hr0 : 0 ≤ 1 - t := nonneg_one_sub ht1
  have hexp : (t * u + (1 - t) * v) * (t * u + (1 - t) * v)
      = ((t * t) * (u * u) + (t * (1 - t)) * (u * v)) + ((1 - t) * t) * (v * u)
        + ((1 - t) * (1 - t)) * (v * v) := by
    rw [sq_add (t * u) ((1 - t) * v)]
    rw [mul_mul_mul t u t u, mul_mul_mul t u (1 - t) v,
        mul_mul_mul (1 - t) v t u, mul_mul_mul (1 - t) v (1 - t) v]
  have hmid : (t * (1 - t)) * (u * v) + ((1 - t) * t) * (v * u)
      ≤ (t * (1 - t)) * (u * u) + (t * (1 - t)) * (v * v) := by
    have hc : ((1 - t) * t) * (v * u) = (t * (1 - t)) * (v * u) := by
      rw [Rat.mul_comm (1 - t) t]
    rw [hc, ← Rat.mul_add (t * (1 - t)) (u * v) (v * u),
        ← Rat.mul_add (t * (1 - t)) (u * u) (v * v)]
    exact Rat.mul_le_mul_of_nonneg_left (amgm u v) (Rat.mul_nonneg ht0 hr0)
  have hcomb : ((t * t) * (u * u) + (t * (1 - t)) * (u * v)) + ((1 - t) * t) * (v * u)
        + ((1 - t) * (1 - t)) * (v * v)
      ≤ ((t * t) * (u * u) + (t * (1 - t)) * (u * u))
        + ((t * (1 - t)) * (v * v) + ((1 - t) * (1 - t)) * (v * v)) := by
    rw [Rat.add_assoc ((t * t) * (u * u)) ((t * (1 - t)) * (u * v)) (((1 - t) * t) * (v * u))]
    have hstep := add_le_add (add_le_add (Rat.le_refl (a := (t * t) * (u * u))) hmid)
      (Rat.le_refl (a := ((1 - t) * (1 - t)) * (v * v)))
    rw [Rat.add_assoc ((t * t) * (u * u))
          (((t * (1 - t)) * (u * u)) + ((t * (1 - t)) * (v * v)))
          (((1 - t) * (1 - t)) * (v * v))]
      at hstep
    rw [Rat.add_assoc ((t * (1 - t)) * (u * u)) ((t * (1 - t)) * (v * v))
          (((1 - t) * (1 - t)) * (v * v))]
      at hstep
    rw [← Rat.add_assoc ((t * t) * (u * u)) ((t * (1 - t)) * (u * u))
          (((t * (1 - t)) * (v * v)) + ((1 - t) * (1 - t)) * (v * v))]
      at hstep
    exact hstep
  have hid1 : (t * t) * (u * u) + (t * (1 - t)) * (u * u) = t * (u * u) := by
    rw [← Rat.add_mul (t * t) (t * (1 - t)) (u * u), ← Rat.mul_add t t (1 - t),
        add_one_sub t, Rat.mul_one t]
  have hid2 : (t * (1 - t)) * (v * v) + ((1 - t) * (1 - t)) * (v * v) = (1 - t) * (v * v) := by
    rw [← Rat.add_mul (t * (1 - t)) ((1 - t) * (1 - t)) (v * v), Rat.mul_comm t (1 - t),
        ← Rat.mul_add (1 - t) t (1 - t), add_one_sub t, Rat.mul_one (1 - t)]
  calc (t * u + (1 - t) * v) * (t * u + (1 - t) * v)
      = ((t * t) * (u * u) + (t * (1 - t)) * (u * v)) + ((1 - t) * t) * (v * u)
        + ((1 - t) * (1 - t)) * (v * v) := hexp
    _ ≤ ((t * t) * (u * u) + (t * (1 - t)) * (u * u))
        + ((t * (1 - t)) * (v * v) + ((1 - t) * (1 - t)) * (v * v)) := hcomb
    _ = t * (u * u) + (1 - t) * (v * v) := by rw [hid1, hid2]

/-- 线性组合的变量替换：`(5.48)` 里 `f` 只通过 `a + b − 1` 依赖 `(a,b)`。 -/
theorem lin_arg (t a b a' b' : Rat) :
    (t * a + (1 - t) * a') + (t * b + (1 - t) * b') - 1
      = t * (a + b - 1) + (1 - t) * (a' + b' - 1) := by
  have hneg1 : t * (-1) + (1 - t) * (-1) = -1 := by
    rw [← Rat.add_mul t (1 - t) (-1), add_one_sub t, Rat.one_mul (-1)]
  calc (t * a + (1 - t) * a') + (t * b + (1 - t) * b') - 1
      = ((t * a + (1 - t) * a') + (t * b + (1 - t) * b')) + (-1) := by
          rw [Rat.sub_eq_add_neg]
    _ = ((t * a + t * b) + ((1 - t) * a' + (1 - t) * b')) + (-1) := by
          rw [add_swap_mid (t * a) ((1 - t) * a') (t * b) ((1 - t) * b')]
    _ = (t * (a + b) + (1 - t) * (a' + b')) + (-1) := by
          rw [← Rat.mul_add t a b, ← Rat.mul_add (1 - t) a' b']
    _ = (t * (a + b) + (1 - t) * (a' + b')) + (t * (-1) + (1 - t) * (-1)) :=
          congrArg (fun x => (t * (a + b) + (1 - t) * (a' + b')) + x) hneg1.symm
    _ = (t * (a + b) + t * (-1)) + ((1 - t) * (a' + b') + (1 - t) * (-1)) := by
          rw [add_swap_mid (t * (a + b)) ((1 - t) * (a' + b')) (t * (-1)) ((1 - t) * (-1))]
    _ = t * (a + b + -1) + (1 - t) * (a' + b' + -1) := by
          rw [← Rat.mul_add t (a + b) (-1), ← Rat.mul_add (1 - t) (a' + b') (-1)]
    _ = t * (a + b - 1) + (1 - t) * (a' + b' - 1) := by
          rw [← Rat.sub_eq_add_neg (a + b) 1, ← Rat.sub_eq_add_neg (a' + b') 1]

/-- **f 的两点凸性**（证掉 `FConvex`）：Jensen 的方向在两点形式下成立。 -/
theorem f2_convex : FConvex := by
  intro a b a' b' t ht0 ht1
  show pos ((t * a + (1 - t) * a') + (t * b + (1 - t) * b') - 1)
        * pos ((t * a + (1 - t) * a') + (t * b + (1 - t) * b') - 1)
      ≤ t * (pos (a + b - 1) * pos (a + b - 1))
        + (1 - t) * (pos (a' + b' - 1) * pos (a' + b' - 1))
  rw [lin_arg t a b a' b']
  have hp : pos (t * (a + b - 1) + (1 - t) * (a' + b' - 1))
      ≤ t * pos (a + b - 1) + (1 - t) * pos (a' + b' - 1) := pos_convex ht0 ht1
  have h1 := sq_monotone_nonneg (pos_nonneg _) hp
  have h2 := sq_convex_nonneg (t := t) (u := pos (a + b - 1)) (v := pos (a' + b' - 1)) ht0 ht1
  exact Rat.le_trans h1 h2

/-! ## 11. 多点离散 Jensen（已证）

本节证掉第 8 节的 `JensenDir`。路线：
  * `Convex1 f`（两点凸性）⇒ `ConvexScaled f`（缩放形式，取 `t = a/(a+b)`）；
  * 对点列归纳，用 `ConvexScaled` 把"头一项"与"尾部重心"合并；
  * 权重和为 0 时所有权重为 0，两边都是 0，所以不需要 `lsum w ≠ 0`；
  * 权重和为 1 时用 `1⁻¹ = 1` 消掉除法。 -/

/-- `(a·c)·x = (a·x)·c`。 -/
theorem mul_inv_swap (a c x : Rat) : (a * c) * x = (a * x) * c := by
  rw [Rat.mul_assoc a c x, Rat.mul_comm c x, ← Rat.mul_assoc a x c]

/-- `s * (y * s⁻¹) = y`。 -/
theorem mul_mul_inv_cancel (y s : Rat) (hs : s ≠ 0) : s * (y * s⁻¹) = y := by
  rw [Rat.mul_comm s (y * s⁻¹), Rat.mul_assoc y s⁻¹ s, Rat.inv_mul_cancel s hs, Rat.mul_one y]

/-- `s * (y / s) = y`。 -/
theorem mul_div_cancel' (y s : Rat) (hs : s ≠ 0) : s * (y / s) = y := by
  rw [Rat.div_def, mul_mul_inv_cancel y s hs]

/-- 非负的两项之和为 0 ⇒ 两项都为 0。 -/
theorem add_eq_zero_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 :=
  ⟨Rat.le_antisymm (by rw [← h]; exact le_add_of_nonneg_right a b hb) ha,
   Rat.le_antisymm (by rw [← h]; exact le_add_of_nonneg_left a b ha) hb⟩

/-- 列表各项非负且和为 0 ⇒ 各项都是 0。 -/
theorem all_zero_of_lsum_zero {l : List Rat} (h : ∀ a ∈ l, 0 ≤ a) (h0 : lsum l = 0) :
    ∀ a ∈ l, a = 0 := by
  induction l with
  | nil =>
    intro a ha
    nomatch ha
  | cons c l ih =>
    intro a ha
    have hc : 0 ≤ c := h c (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ b ∈ l, 0 ≤ b := fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
    have hl0 : 0 ≤ lsum l := lsum_nonneg hrest
    have hsum : c + lsum l = 0 := h0
    have hparts : c = 0 ∧ lsum l = 0 := add_eq_zero_of_nonneg hc hl0 hsum
    cases List.mem_cons.mp ha with
    | inl h' => exact h'.trans hparts.1
    | inr h' => exact ih hrest hparts.2 a h'

/-- 权重全为 0 ⇒ 加权和为 0。 -/
theorem lsum_zipWith_mul_zero (g : Rat → Rat) :
    ∀ (w l : List Rat), (∀ t ∈ w, t = 0) →
      lsum (List.zipWith (fun t y => t * g y) w l) = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: w, x :: l, h => by
    have ha : a = 0 := h a (List.mem_cons.mpr (Or.inl rfl))
    have hw : ∀ t ∈ w, t = 0 := fun t ht => h t (List.mem_cons.mpr (Or.inr ht))
    have h0 : a * g x = 0 := by rw [ha, Rat.zero_mul]
    show a * g x + lsum (List.zipWith (fun t y => t * g y) w l) = 0
    rw [h0, lsum_zipWith_mul_zero g w l hw, Rat.zero_add]

/-- 权重全为 0 ⇒ 加权和为 0（`g` 取恒等）。 -/
theorem lsum_zipWith_mul_zero_id (w l : List Rat) (h : ∀ t ∈ w, t = 0) :
    lsum (List.zipWith (fun t y => t * y) w l) = 0 :=
  lsum_zipWith_mul_zero (fun y => y) w l h

/-- **两点凸性 ⇒ 缩放形式**（取 `t = a/(a+b)`）。 -/
theorem convex_scaled_of_convex {f : Rat → Rat} (hconv : Convex1 f) :
    ConvexScaled f := by
  intro x y a b ha hb hs
  have hs0 : 0 ≤ a + b := Rat.add_nonneg ha hb
  have hspos : 0 < a + b := Rat.lt_of_le_of_ne hs0 (Ne.symm hs)
  have hinv0 : 0 ≤ (a + b)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hspos)
  have ht0 : 0 ≤ a / (a + b) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg ha hinv0
  have h1mt : 1 - a / (a + b) = b * (a + b)⁻¹ := by
    have hs1 : (a + b) * (a + b)⁻¹ = 1 := Rat.mul_inv_cancel (a + b) hs
    have hsa : (a + b) + -a = b := by
      rw [Rat.add_comm a b, Rat.add_assoc b a (-a), Rat.add_neg_cancel, Rat.add_zero]
    rw [Rat.div_def a (a + b), Rat.sub_eq_add_neg 1 (a * (a + b)⁻¹), ← hs1,
        ← Rat.neg_mul a (a + b)⁻¹, ← Rat.add_mul, hsa]
  have ht1 : a / (a + b) ≤ 1 :=
    (Rat.le_iff_sub_nonneg (a / (a + b)) 1).mpr
      (by rw [h1mt]; exact Rat.mul_nonneg hb hinv0)
  have hid : a / (a + b) * x + (1 - a / (a + b)) * y = (a * x + b * y) / (a + b) := by
    rw [h1mt, Rat.div_def a (a + b), Rat.div_def (a * x + b * y) (a + b),
        mul_inv_swap a (a + b)⁻¹ x, mul_inv_swap b (a + b)⁻¹ y, ← Rat.add_mul]
  have hrhs : (a + b) * (a / (a + b) * f x + (1 - a / (a + b)) * f y)
      = a * f x + b * f y := by
    rw [h1mt, Rat.div_def a (a + b),
        Rat.mul_add (a + b) (a * (a + b)⁻¹ * f x) (b * (a + b)⁻¹ * f y),
        mul_inv_swap a (a + b)⁻¹ (f x), mul_inv_swap b (a + b)⁻¹ (f y),
        mul_mul_inv_cancel (a * f x) (a + b) hs, mul_mul_inv_cancel (b * f y) (a + b) hs]
  have hmul : (a + b) * f (a / (a + b) * x + (1 - a / (a + b)) * y)
      ≤ (a + b) * (a / (a + b) * f x + (1 - a / (a + b)) * f y) :=
    Rat.mul_le_mul_of_nonneg_left (hconv x y (a / (a + b)) ht0 ht1) hs0
  rw [hid, hrhs] at hmul
  exact hmul

/-- **多点离散 Jensen（缩放形式）**：凸函数在重心处的值不超过加权平均。
    权重非负、长度相同；权重和为 0 时两边都是 0，所以不需要 `lsum w ≠ 0`。 -/
theorem jensen_scaled {f : Rat → Rat} (hconv : ConvexScaled f) :
    ∀ (l w : List Rat), l.length = w.length → (∀ t ∈ w, 0 ≤ t) →
      lsum w * f (lsum (List.zipWith (fun t y => t * y) w l) / lsum w) ≤
        lsum (List.zipWith (fun t y => t * f y) w l) := by
  intro l
  induction l with
  | nil =>
    intro w hlen hw
    cases w with
    | nil =>
      show (0 : Rat) * f (0 / 0) ≤ 0
      rw [Rat.zero_mul]
      exact Rat.le_refl
    | cons _ _ => nomatch hlen
  | cons x l' ih =>
    intro w hlen hw
    cases w with
    | nil => nomatch hlen
    | cons a w' =>
      have hlen' : l'.length = w'.length := Nat.add_one_inj.mp hlen
      have ha : 0 ≤ a := hw a (List.mem_cons.mpr (Or.inl rfl))
      have hw' : ∀ t ∈ w', 0 ≤ t := fun t ht => hw t (List.mem_cons.mpr (Or.inr ht))
      have hs'0 : 0 ≤ lsum w' := lsum_nonneg hw'
      show (a + lsum w') * f ((a * x + lsum (List.zipWith (fun t y => t * y) w' l')) / (a + lsum w'))
            ≤ a * f x + lsum (List.zipWith (fun t y => t * f y) w' l')
      by_cases hs0 : a + lsum w' = 0
      · have hparts : a = 0 ∧ lsum w' = 0 := add_eq_zero_of_nonneg ha hs'0 hs0
        have hz : ∀ t ∈ w', t = 0 := all_zero_of_lsum_zero hw' hparts.2
        have hB' : lsum (List.zipWith (fun t y => t * f y) w' l') = 0 :=
          lsum_zipWith_mul_zero f w' l' hz
        rw [hs0, Rat.zero_mul, hparts.1, hB', Rat.zero_mul, Rat.zero_add]
        exact Rat.le_refl
      · by_cases hs' : lsum w' = 0
        · have hz : ∀ t ∈ w', t = 0 := all_zero_of_lsum_zero hw' hs'
          have hA' : lsum (List.zipWith (fun t y => t * y) w' l') = 0 :=
            lsum_zipWith_mul_zero_id w' l' hz
          have hB' : lsum (List.zipWith (fun t y => t * f y) w' l') = 0 :=
            lsum_zipWith_mul_zero f w' l' hz
          have ha0 : a ≠ 0 := by
            intro hc
            exact hs0 (by rw [hc, hs', Rat.zero_add])
          have hx : a * x / a = x := by
            rw [Rat.mul_comm a x]
            exact Rat.mul_div_cancel ha0
          rw [hs', hA', hB', Rat.add_zero a, Rat.add_zero (a * x), hx, Rat.add_zero (a * f x)]
          exact Rat.le_refl
        · have hih : lsum w' * f (lsum (List.zipWith (fun t y => t * y) w' l') / lsum w')
              ≤ lsum (List.zipWith (fun t y => t * f y) w' l') := ih w' hlen' hw'
          have hcs : (a + lsum w')
                * f ((a * x + lsum w' * (lsum (List.zipWith (fun t y => t * y) w' l') / lsum w'))
                     / (a + lsum w'))
              ≤ a * f x
                + lsum w' * f (lsum (List.zipWith (fun t y => t * y) w' l') / lsum w') :=
            hconv x (lsum (List.zipWith (fun t y => t * y) w' l') / lsum w') a (lsum w') ha hs'0 hs0
          have hA'' : lsum w' * (lsum (List.zipWith (fun t y => t * y) w' l') / lsum w')
              = lsum (List.zipWith (fun t y => t * y) w' l') :=
            mul_div_cancel' _ (lsum w') hs'
          rw [hA''] at hcs
          have hstep : a * f x
                + lsum w' * f (lsum (List.zipWith (fun t y => t * y) w' l') / lsum w')
              ≤ a * f x + lsum (List.zipWith (fun t y => t * f y) w' l') :=
            (Rat.add_le_add_left (c := a * f x)).mpr hih
          exact Rat.le_trans hcs hstep

/-- **多点离散 Jensen**（权重和为 1）：凸函数在重心处的值不超过加权平均。 -/
theorem jensen_list {f : Rat → Rat} (hconv : ConvexScaled f) (l w : List Rat)
    (hlen : l.length = w.length) (hw : ∀ t ∈ w, 0 ≤ t) (h1 : lsum w = 1) :
    f (lsum (List.zipWith (fun t y => t * y) w l)) ≤
      lsum (List.zipWith (fun t y => t * f y) w l) := by
  have h := jensen_scaled hconv l w hlen hw
  have hinv1 : (1 : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)
  rw [h1, Rat.div_def, hinv1, Rat.mul_one, Rat.one_mul] at h
  exact h

/-- **证掉 `JensenDir`**：凸性假设下的多点离散 Jensen。 -/
theorem jensen_dir (f : Rat → Rat) : JensenDir f :=
  fun hconv l w hlen hw h1 => jensen_list (convex_scaled_of_convex hconv) l w hlen hw h1

/-! ## 12. f 的两点形式多点 Jensen（对应 (5.49) 里 `e^{-2}∬g ≥ f(A_1,A_2)`）

`f2 a b` 只通过 `a + b` 依赖 `(a,b)`，所以两点形式的 Jensen 可以化归为一元 Jensen：
`g1 s = (s−1)_+²` 是凸的，且 `f2 a b = g1 (a + b)`。 -/

/-- `f2` 的一元化：`g1 s = (s−1)_+²`。 -/
def g1 (s : Rat) : Rat := pos (s - 1) * pos (s - 1)

theorem f2_eq_g1 (a b : Rat) : f2 a b = g1 (a + b) := rfl

/-- `g1` 是凸的（与第 10 节 `f2_convex` 同一路线，但只有一元）。 -/
theorem g1_convex : Convex1 g1 := by
  intro x y t ht0 ht1
  show pos (t * x + (1 - t) * y - 1) * pos (t * x + (1 - t) * y - 1) ≤
       t * (pos (x - 1) * pos (x - 1)) + (1 - t) * (pos (y - 1) * pos (y - 1))
  have hneg1 : t * (-1) + (1 - t) * (-1) = -1 := by
    rw [← Rat.add_mul t (1 - t) (-1), add_one_sub t, Rat.one_mul (-1)]
  have hlin : t * x + (1 - t) * y - 1 = t * (x - 1) + (1 - t) * (y - 1) := by
    calc t * x + (1 - t) * y - 1
        = (t * x + (1 - t) * y) + (-1) := by rw [Rat.sub_eq_add_neg]
      _ = (t * x + (1 - t) * y) + (t * (-1) + (1 - t) * (-1)) :=
            congrArg (fun z => (t * x + (1 - t) * y) + z) hneg1.symm
      _ = (t * x + t * (-1)) + ((1 - t) * y + (1 - t) * (-1)) := by
            rw [add_swap_mid (t * x) ((1 - t) * y) (t * (-1)) ((1 - t) * (-1))]
      _ = t * (x + -1) + (1 - t) * (y + -1) := by
            rw [← Rat.mul_add t x (-1), ← Rat.mul_add (1 - t) y (-1)]
      _ = t * (x - 1) + (1 - t) * (y - 1) := by
            rw [← Rat.sub_eq_add_neg x 1, ← Rat.sub_eq_add_neg y 1]
  rw [hlin]
  have hp : pos (t * (x - 1) + (1 - t) * (y - 1)) ≤ t * pos (x - 1) + (1 - t) * pos (y - 1) :=
    pos_convex ht0 ht1
  have hsq := sq_monotone_nonneg (pos_nonneg _) hp
  have hcv := sq_convex_nonneg (t := t) (u := pos (x - 1)) (v := pos (y - 1)) ht0 ht1
  exact Rat.le_trans hsq hcv

/-- 加权和按分量可加：`Σ w·p.1 + Σ w·p.2 = Σ w·(p.1+p.2)`。 -/
theorem lsum_zipWith_add : ∀ (w : List Rat) (l : List (Rat × Rat)), l.length = w.length →
    lsum (List.zipWith (fun t x => t * x) w (l.map Prod.fst))
      + lsum (List.zipWith (fun t x => t * x) w (l.map Prod.snd))
      = lsum (List.zipWith (fun t p => t * (p.1 + p.2)) w l)
  | [], [], _ => by
    show (0 : Rat) + 0 = 0
    rw [Rat.zero_add]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: w, p :: l, h => by
    have hlen' : l.length = w.length := Nat.add_one_inj.mp h
    show (a * p.1 + lsum (List.zipWith (fun t x => t * x) w (l.map Prod.fst)))
        + (a * p.2 + lsum (List.zipWith (fun t x => t * x) w (l.map Prod.snd)))
        = a * (p.1 + p.2) + lsum (List.zipWith (fun t q => t * (q.1 + q.2)) w l)
    rw [Rat.mul_add a p.1 p.2, ← lsum_zipWith_add w l hlen',
        add_swap_mid (a * p.1) (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.fst)))
          (a * p.2) (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.snd)))]

/-- `Σ w·g(p.1+p.2)` 等于在 `map` 后的点列上取 `g`。 -/
theorem lsum_zipWith_map_add (g : Rat → Rat) :
    ∀ (w : List Rat) (l : List (Rat × Rat)), l.length = w.length →
      lsum (List.zipWith (fun t s => t * g s) w (l.map (fun p => p.1 + p.2)))
        = lsum (List.zipWith (fun t p => t * g (p.1 + p.2)) w l)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: w, p :: l, h => by
    have hlen' : l.length = w.length := Nat.add_one_inj.mp h
    show a * g (p.1 + p.2) + lsum (List.zipWith (fun t s => t * g s) w (l.map (fun q => q.1 + q.2)))
        = a * g (p.1 + p.2) + lsum (List.zipWith (fun t q => t * g (q.1 + q.2)) w l)
    rw [lsum_zipWith_map_add g w l hlen']

/-- `Σ w·g1(p.1+p.2) = Σ w·f2 p.1 p.2`。 -/
theorem lsum_zipWith_g1_f2 : ∀ (w : List Rat) (l : List (Rat × Rat)), l.length = w.length →
    lsum (List.zipWith (fun t p => t * g1 (p.1 + p.2)) w l)
      = lsum (List.zipWith (fun t p => t * f2 p.1 p.2) w l)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: w, p :: l, h => by
    have hlen' : l.length = w.length := Nat.add_one_inj.mp h
    show a * g1 (p.1 + p.2) + lsum (List.zipWith (fun t q => t * g1 (q.1 + q.2)) w l)
        = a * f2 p.1 p.2 + lsum (List.zipWith (fun t q => t * f2 q.1 q.2) w l)
    rw [f2_eq_g1 p.1 p.2, lsum_zipWith_g1_f2 w l hlen']

/-- **f 的两点形式多点 Jensen**：对应 (5.49) 里 `e^{-2}∬g ≥ f(A_1,A_2)` 的方向。
    权重和为 1、权重非负、长度相同。 -/
theorem f2_jensen_pair (l : List (Rat × Rat)) (w : List Rat)
    (hlen : l.length = w.length) (hw : ∀ t ∈ w, 0 ≤ t) (h1 : lsum w = 1) :
    f2 (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.fst)))
       (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.snd)))
      ≤ lsum (List.zipWith (fun t p => t * f2 p.1 p.2) w l) := by
  have hl3 : (l.map (fun p => p.1 + p.2)).length = w.length := by
    rw [List.length_map]; exact hlen
  have hj := jensen_list (convex_scaled_of_convex g1_convex) (l.map (fun p => p.1 + p.2)) w hl3 hw h1
  rw [lsum_zipWith_map_add g1 w l hlen] at hj
  have hmap : lsum (List.zipWith (fun t x => t * x) w (l.map (fun p => p.1 + p.2)))
      = lsum (List.zipWith (fun t p => t * (p.1 + p.2)) w l) :=
    lsum_zipWith_map_add (fun s => s) w l hlen
  rw [hmap] at hj
  rw [lsum_zipWith_g1_f2 w l hlen] at hj
  have hlhs : f2 (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.fst)))
      (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.snd)))
      = g1 (lsum (List.zipWith (fun t p => t * (p.1 + p.2)) w l)) := by
    show g1 (lsum (List.zipWith (fun t x => t * x) w (l.map Prod.fst))
            + lsum (List.zipWith (fun t x => t * x) w (l.map Prod.snd)))
        = g1 (lsum (List.zipWith (fun t p => t * (p.1 + p.2)) w l))
    rw [lsum_zipWith_add w l hlen]
  rw [hlhs]
  exact hj

/-! ## 13. 推论 LP 的方向逻辑（已证）

(5.44) 的链条是
    ∫F dP = ∫P(−F′)dt ≥ ∫B(−F′)dt = ∫F dB ,
其中只有中间一步是"方向"：P ≥ B 逐点、−F′ ≥ 0 ⇒ 加权和比较。
两端是 layer cake 与 Stieltjes 分部积分的恒等式。本节给出这三步的离散影子。 -/

/-- 权重与值的逐项乘积之和。 -/
def wsum (w l : List Rat) : Rat := lsum (List.zipWith (fun t x => t * x) w l)

/-- **加权单调性**：权重非负、逐点 `b ≤ p` ⇒ `Σ w·b ≤ Σ w·p`。
    这就是 `∫B(−F′) ≤ ∫P(−F′)` 的离散影子，也是 Remark 7.2 的中间一步。 -/
theorem wsum_le_wsum_of_pw (w b p : List Rat)
    (hw : ∀ t ∈ w, 0 ≤ t) (h : PwLe b p) : wsum w b ≤ wsum w p := by
  induction w generalizing b p with
  | nil =>
    show (0 : Rat) ≤ 0
    exact Rat.le_refl
  | cons a w ih =>
    have ha : 0 ≤ a := hw a (List.mem_cons.mpr (Or.inl rfl))
    have hw' : ∀ t ∈ w, 0 ≤ t := fun t ht => hw t (List.mem_cons.mpr (Or.inr ht))
    cases b with
    | nil =>
      cases p with
      | nil =>
        show (0 : Rat) ≤ 0
        exact Rat.le_refl
      | cons _ _ => nomatch h
    | cons b b' =>
      cases p with
      | nil => nomatch h
      | cons p p' =>
        have hrest : wsum w b' ≤ wsum w p' := ih b' p' hw' h.2
        show a * b + wsum w b' ≤ a * p + wsum w p'
        exact add_le_add (Rat.mul_le_mul_of_nonneg_left h.1 ha) hrest

/-- 指示函数 `x < t`（离散 layer cake 的基本块）。 -/
def ind (x t : Rat) : Rat := if x < t then 1 else 0

/-- 离散 layer cake：`x` 处取"所有高于 `x` 的层权之和"。 -/
def layerSum (w lev : List Rat) (x : Rat) : Rat :=
  lsum (List.zipWith (fun wk tk => wk * ind x tk) w lev)

/-- 计数函数：`h` 中小于 `t` 的项数（论文里 `P(t)` 的离散影子）。 -/
def cnt (h : List Rat) (t : Rat) : Rat := lsum (h.map (fun x => ind x t))

theorem layerSum_nil_left (lev : List Rat) (x : Rat) : layerSum [] lev x = 0 := rfl

theorem layerSum_nil_right (a : Rat) (w lev : List Rat) (x : Rat) :
    layerSum (a :: w) [] x = 0 := rfl

theorem lsum_map_congr {α : Type} : ∀ (l : List α) (f g : α → Rat),
    (∀ x ∈ l, f x = g x) → lsum (l.map f) = lsum (l.map g)
  | [], _, _, _ => rfl
  | a :: l, f, g, h => by
    have ha : f a = g a := h a (List.mem_cons.mpr (Or.inl rfl))
    have hl : lsum (l.map f) = lsum (l.map g) :=
      lsum_map_congr l f g (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    show f a + lsum (l.map f) = g a + lsum (l.map g)
    rw [ha, hl]

theorem lsum_map_zero {α : Type} : ∀ (l : List α), lsum (l.map (fun _ => (0 : Rat))) = 0
  | [] => rfl
  | _ :: l => by
    show (0 : Rat) + lsum (l.map (fun _ => (0 : Rat))) = 0
    rw [Rat.zero_add]
    exact lsum_map_zero l

theorem lsum_map_le {α : Type} : ∀ (l : List α) (f g : α → Rat),
    (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) ≤ lsum (l.map g)
  | [], _, _, _ => Rat.le_refl
  | a :: l, f, g, h => by
    have ha : f a ≤ g a := h a (List.mem_cons.mpr (Or.inl rfl))
    have hl : lsum (l.map f) ≤ lsum (l.map g) :=
      lsum_map_le l f g (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    show f a + lsum (l.map f) ≤ g a + lsum (l.map g)
    exact add_le_add ha hl

theorem lsum_map_add {α : Type} (l : List α) (f g : α → Rat) :
    lsum (l.map (fun x => f x + g x)) = lsum (l.map f) + lsum (l.map g) := by
  induction l with
  | nil =>
    show (0 : Rat) = 0 + 0
    rw [Rat.zero_add]
  | cons a l ih =>
    show f a + g a + lsum (l.map (fun x => f x + g x))
        = (f a + lsum (l.map f)) + (g a + lsum (l.map g))
    rw [ih, add_swap_mid (f a) (g a) (lsum (l.map f)) (lsum (l.map g))]

theorem lsum_map_mul_left {α : Type} (l : List α) (a : Rat) (f : α → Rat) :
    lsum (l.map (fun x => a * f x)) = a * lsum (l.map f) := by
  induction l with
  | nil =>
    show (0 : Rat) = a * 0
    rw [Rat.mul_zero]
  | cons x l ih =>
    show a * f x + lsum (l.map (fun y => a * f y)) = a * (f x + lsum (l.map f))
    rw [ih, Rat.mul_add]

/-- **双重求和交换**：layer cake 的离散影子。
    `Σ_x Σ_k w_k·[x < t_k] = Σ_k w_k·(Σ_x [x < t_k])`。 -/
theorem layerSum_swap (h w lev : List Rat) :
    lsum (h.map (fun x => layerSum w lev x))
      = lsum (List.zipWith (fun wk tk => wk * lsum (h.map (fun x => ind x tk))) w lev) := by
  induction w generalizing lev with
  | nil =>
    have hz : lsum (h.map (fun x => layerSum [] lev x)) = 0 :=
      (lsum_map_congr h (fun x => layerSum [] lev x) (fun _ => (0 : Rat))
        (fun x _ => layerSum_nil_left lev x)).trans (lsum_map_zero h)
    show lsum (h.map (fun x => layerSum [] lev x)) = 0
    exact hz
  | cons a w ih =>
    cases lev with
    | nil =>
      have hz : lsum (h.map (fun x => layerSum (a :: w) [] x)) = 0 :=
        (lsum_map_congr h (fun x => layerSum (a :: w) [] x) (fun _ => (0 : Rat))
          (fun x _ => layerSum_nil_right a w [] x)).trans (lsum_map_zero h)
      show lsum (h.map (fun x => layerSum (a :: w) [] x)) = 0
      exact hz
    | cons t lev' =>
      show lsum (h.map (fun x => a * ind x t + layerSum w lev' x))
          = a * lsum (h.map (fun x => ind x t))
            + lsum (List.zipWith (fun wk tk => wk * lsum (h.map (fun x => ind x tk))) w lev')
      rw [lsum_map_add h (fun x => a * ind x t) (fun x => layerSum w lev' x),
          lsum_map_mul_left h a (fun x => ind x t), ih lev']

/-- `0 ≤ 1`（核心库没有现成引理，由 `Rat.nonneg_total` 得到）。 -/
theorem zero_le_one : (0 : Rat) ≤ 1 := by
  cases Rat.nonneg_total (1 : Rat) with
  | inl h => exact h
  | inr h =>
    have h2 : 0 ≤ (-1 : Rat) * (-1 : Rat) := Rat.mul_nonneg h h
    have h3 : (-1 : Rat) * (-1 : Rat) = 1 := by
      rw [Rat.neg_mul 1 (-1), Rat.mul_neg 1 1, Rat.neg_neg (1 * 1), Rat.mul_one 1]
    rw [h3] at h2
    exact h2

/-- `a ≤ b`、`b < c` ⇒ `a < c`（核心库没有现成引理）。 -/
theorem lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : a ≤ c := Rat.le_trans hab (Rat.le_of_lt hbc)
  have h2 : a ≠ c := by
    intro heq
    rw [heq] at hab
    exact (Rat.not_lt.mpr hab) hbc
  exact Rat.lt_iff_le_and_ne.mpr ⟨h1, h2⟩

/-- 指示函数关于 `x` 反单调。 -/
theorem ind_antitone {x y : Rat} (hxy : x ≤ y) (b : Rat) : ind y b ≤ ind x b := by
  show (if y < b then (1 : Rat) else 0) ≤ (if x < b then (1 : Rat) else 0)
  by_cases hy : y < b
  · have hx : x < b := lt_of_le_of_lt hxy hy
    rw [if_pos hy, if_pos hx]
    exact Rat.le_refl
  · rw [if_neg hy]
    by_cases hx : x < b
    · rw [if_pos hx]
      exact zero_le_one
    · rw [if_neg hx]
      exact Rat.le_refl

theorem pw_zipWith_mem {f1 f2 : Rat → Rat → Rat} :
    ∀ (w lev : List Rat), (∀ a ∈ w, ∀ b, f1 a b ≤ f2 a b) →
      PwLe (List.zipWith f1 w lev) (List.zipWith f2 w lev)
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | a :: w, b :: lev, h =>
    ⟨h a (List.mem_cons.mpr (Or.inl rfl)) b,
     pw_zipWith_mem w lev (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))⟩

/-- **`layerSum` 关于 `x` 反单调**：`x ≤ y` 时 `layerSum y ≤ layerSum x`。
    这是"F 递减 ⇒ 右端点阶梯函数是下界"的离散影子。 -/
theorem layerSum_antitone (w lev : List Rat) (hw : ∀ t ∈ w, 0 ≤ t) {x y : Rat} (hxy : x ≤ y) :
    layerSum w lev y ≤ layerSum w lev x := by
  show lsum (List.zipWith (fun wk tk => wk * ind y tk) w lev)
      ≤ lsum (List.zipWith (fun wk tk => wk * ind x tk) w lev)
  apply lsum_le_lsum_of_pw
  apply pw_zipWith_mem
  intro a ha b
  exact Rat.mul_le_mul_of_nonneg_left (ind_antitone hxy b) (hw a ha)

/-- 列表最后一个元素（空表取 0）。 -/
def lastOf : List Rat → Rat
  | [] => 0
  | [x] => x
  | _ :: l => lastOf l

theorem sub_add_sub_cancel' (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg b c, Rat.sub_eq_add_neg a c]
  rw [Rat.add_assoc a (-b) (b + -c), ← Rat.add_assoc (-b) b (-c),
      Rat.add_comm (-b) b, Rat.add_neg_cancel b, Rat.zero_add (-c)]

/-- **离散分部求和**（Stieltjes 分部积分的离散影子）：
    相邻层上 `F` 的差分之和等于两端之差。 -/
theorem lsum_zipWith_sub_telescope (F : Rat → Rat) :
    ∀ (b0 : Rat) (B : List Rat),
      lsum (List.zipWith (fun a b => F a - F b) (b0 :: B) B) = F b0 - F (lastOf (b0 :: B))
  | b0, [] => by
    show (0 : Rat) = F b0 - F b0
    rw [Rat.sub_self]
  | b0, b1 :: B => by
    show (F b0 - F b1) + lsum (List.zipWith (fun a b => F a - F b) (b1 :: B) B)
        = F b0 - F (lastOf (b1 :: B))
    rw [lsum_zipWith_sub_telescope F b1 B,
        sub_add_sub_cancel' (F b0) (F b1) (F (lastOf (b1 :: B)))]

theorem zipWith_map_right (f : Rat → Rat → Rat) (g : Rat → Rat) :
    ∀ (w lev : List Rat),
      List.zipWith f w (lev.map g) = List.zipWith (fun a b => f a (g b)) w lev
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: w, b :: lev => by
    show f a (g b) :: List.zipWith f w (lev.map g)
        = f a (g b) :: List.zipWith (fun x y => f x (g y)) w lev
    rw [zipWith_map_right f g w lev]

/-- **推论 LP 的方向逻辑**（(5.44) 的离散影子）：
    若 `F` 在每个 `h_i` 处都不低于 layer cake 阶梯函数 `layerSum w lev`，
    权重 `w` 非负，且逐个层上的计数 `cnt h t_k` 都不低于 `B_k`，
    则 `Σ_k w_k·B_k ≤ Σ_i F(h_i)`。 -/
theorem cor_LP_dir (h w lev B : List Rat) (F : Rat → Rat)
    (hw : ∀ t ∈ w, 0 ≤ t)
    (hF : ∀ x ∈ h, layerSum w lev x ≤ F x)
    (hB : PwLe B (lev.map (cnt h))) :
    wsum w B ≤ lsum (h.map F) := by
  calc wsum w B
      ≤ wsum w (lev.map (cnt h)) := wsum_le_wsum_of_pw w B (lev.map (cnt h)) hw hB
    _ = lsum (List.zipWith (fun wk tk => wk * cnt h tk) w lev) := by
        show lsum (List.zipWith (fun wk Bk => wk * Bk) w (lev.map (cnt h)))
            = lsum (List.zipWith (fun wk tk => wk * cnt h tk) w lev)
        rw [zipWith_map_right (fun a b => a * b) (cnt h) w lev]
    _ = lsum (h.map (fun x => layerSum w lev x)) := (layerSum_swap h w lev).symm
    _ ≤ lsum (h.map F) := lsum_map_le h (fun x => layerSum w lev x) F hF

/-- 两层实例：权重取相邻层上 `F` 的差分、层取 `t0, t1`，
    若 `x < t0 < t1`，则 `layerSum` 恰为 `F t0 − F t2`（论文里 `F(1) = 0`）。
    配合 `layerSum_antitone` 就给出 `hF` 的具体来源。 -/
theorem layerSum_two_layers (F : Rat → Rat) (t0 t1 t2 x : Rat)
    (hx0 : x < t0) (h01 : t0 < t1) :
    layerSum [F t0 - F t1, F t1 - F t2] [t0, t1] x = F t0 - F t2 := by
  have hx1 : x < t1 := lt_of_le_of_lt (Rat.le_of_lt hx0) h01
  show (F t0 - F t1) * ind x t0 + ((F t1 - F t2) * ind x t1 + 0) = F t0 - F t2
  have hi0 : ind x t0 = 1 := by show (if x < t0 then (1 : Rat) else 0) = 1; rw [if_pos hx0]
  have hi1 : ind x t1 = 1 := by show (if x < t1 then (1 : Rat) else 0) = 1; rw [if_pos hx1]
  rw [hi0, hi1, Rat.mul_one, Rat.mul_one, Rat.add_zero, sub_add_sub_cancel' (F t0) (F t1) (F t2)]

/-! ## 14. Turán–Hales 尾界的方向逻辑（已证）

(5.42)–(5.43) 的链条是
    P(t) ≥ N − α(G_t) ≥ N − α_max = N(1 − θ t^{-3}) ,
其中 `α(G_t) ≤ α_max = θ N t^{-3}` 来自 Hales 的球堆积定理（输入，不形式化），
`N ≤ 2α_max` 来自 `t ≤ 1` 与 `θ > 1/2`。本节形式化三件"方向"事实：
  * `α ≤ αmax` 与 `e ≥ N − α` 合起来给出 `e ≥ N − αmax`；
  * `1 ≤ 2θ`、`0 ≤ θ`、`0 ≤ N`、`0 < t ≤ 1` 合起来给出 `N ≤ 2·(θ N t^{-3})`；
  * 两者合成 `N(1 − θ t^{-3}) ≤ e`。

组合计数事实"独立数 ≤ α 的 N 点图至少有 N − α 条边"**不在本文件里**：
它需要一整套有限图与列表计数的基础设施（极大分离集、到边集的单射、边数的子列表单调性），
本轮判断代价与收益不成比例，在 `turan_tail_bound` 里留作显式假设 `he : N − α ≤ e`。 -/

/-- `0 < t`、`t ≤ 1` ⇒ `1 ≤ t⁻¹`。 -/
theorem one_le_inv {t : Rat} (ht0 : 0 < t) (ht1 : t ≤ 1) : 1 ≤ t⁻¹ := by
  have hne : t ≠ 0 := Rat.ne_of_gt ht0
  have hinv0 : 0 ≤ t⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr ht0)
  have hmul : t * t⁻¹ ≤ 1 * t⁻¹ := Rat.mul_le_mul_of_nonneg_right ht1 hinv0
  rw [Rat.mul_inv_cancel t hne, Rat.one_mul t⁻¹] at hmul
  exact hmul

theorem zero_le_nat (n : Nat) : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg

/-- `1 ≤ a` ⇒ `1 ≤ a ^ n`。 -/
theorem one_le_pow_of_one_le {a : Rat} (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => by
    show (1 : Rat) ≤ a ^ 0
    rw [Rat.pow_zero a]
    exact Rat.le_refl
  | n + 1 => by
    have ih : 1 ≤ a ^ n := one_le_pow_of_one_le ha n
    have ha0 : 0 ≤ a := Rat.le_trans zero_le_one ha
    have hpn : 0 ≤ a ^ n := Rat.pow_nonneg ha0
    have h1 : 1 * 1 ≤ a ^ n * 1 := Rat.mul_le_mul_of_nonneg_right ih zero_le_one
    have h2 : a ^ n ≤ a ^ n * a := by
      have h2' : a ^ n * 1 ≤ a ^ n * a := Rat.mul_le_mul_of_nonneg_left ha hpn
      rw [Rat.mul_one (a ^ n)] at h2'
      exact h2'
    rw [Rat.one_mul 1, Rat.mul_one (a ^ n)] at h1
    show (1 : Rat) ≤ a ^ (n + 1)
    rw [Rat.pow_succ a n]
    exact Rat.le_trans h1 h2

/-- **Turán 尾界的方向一步**：`α ≤ αmax` 与 `e ≥ N − α` 合起来给出 `e ≥ N − αmax`。
    方向用反（写成 `e ≥ N − αmax` 的反面）会直接把下界变成上界。 -/
theorem turan_tail_dir {N α αmax e : Rat} (h1 : α ≤ αmax) (h2 : N - α ≤ e) :
    N - αmax ≤ e := by
  have hneg : -αmax ≤ -α := Rat.neg_le_neg h1
  have hsub : N - αmax ≤ N - α := by
    rw [Rat.sub_eq_add_neg N αmax, Rat.sub_eq_add_neg N α]
    exact (Rat.add_le_add_left (c := N)).mpr hneg
  exact Rat.le_trans hsub h2

/-- `N ≤ 2·αmax` 的算术部分：`1 ≤ 2θ`、`0 ≤ θ`、`0 ≤ N`、`0 < t ≤ 1`
    合起来给出 `N ≤ 2·(θ·N·t⁻¹^3)`。
    论文里 `θ = π/√18` 满足 `1 ≤ 2θ`；π 的包络在 `LOcert.lean` 里，这里当作输入。 -/
theorem turan_alpha_max_ge_half {θ N t : Rat}
    (hθ0 : 0 ≤ θ) (hθ : 1 ≤ 2 * θ) (hN : 0 ≤ N) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    N ≤ 2 * (θ * N * t⁻¹ ^ 3) := by
  have h3 : 1 ≤ t⁻¹ ^ 3 := one_le_pow_of_one_le (one_le_inv ht0 ht1) 3
  have hθN : 0 ≤ θ * N := Rat.mul_nonneg hθ0 hN
  have ha : 1 * N ≤ (2 * θ) * N := Rat.mul_le_mul_of_nonneg_right hθ hN
  have hb : θ * N ≤ θ * N * t⁻¹ ^ 3 := by
    have hb' : θ * N * 1 ≤ θ * N * t⁻¹ ^ 3 := Rat.mul_le_mul_of_nonneg_left h3 hθN
    rw [Rat.mul_one (θ * N)] at hb'
    exact hb'
  have h2 : 0 ≤ (2 : Rat) := zero_le_nat 2
  calc N = 1 * N := (Rat.one_mul N).symm
    _ ≤ (2 * θ) * N := ha
    _ = 2 * (θ * N) := Rat.mul_assoc 2 θ N
    _ ≤ 2 * (θ * N * t⁻¹ ^ 3) := Rat.mul_le_mul_of_nonneg_left hb h2

/-- **尾界 (5.43) 的形式**：`α ≤ θ N t^{-3}`、`e ≥ N − α`（组合计数事实，作假设），
    加上 `1 ≤ 2θ`、`0 ≤ θ`、`0 ≤ N`、`0 < t ≤ 1`，合起来给出 `N(1 − θ t^{-3}) ≤ e`。 -/
theorem turan_tail_bound {θ N t α e : Rat}
    (hθ0 : 0 ≤ θ) (hθ : 1 ≤ 2 * θ) (hN : 0 ≤ N) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hα : α ≤ θ * N * t⁻¹ ^ 3) (he : N - α ≤ e) :
    N * (1 - θ * t⁻¹ ^ 3) ≤ e := by
  have _ : N ≤ 2 * (θ * N * t⁻¹ ^ 3) := turan_alpha_max_ge_half hθ0 hθ hN ht0 ht1
  have hdir : N - θ * N * t⁻¹ ^ 3 ≤ e := turan_tail_dir hα he
  have h1 : N * (1 - θ * t⁻¹ ^ 3) = N + -(N * (θ * t⁻¹ ^ 3)) := by
    rw [Rat.sub_eq_add_neg 1 (θ * t⁻¹ ^ 3), Rat.mul_add N 1 (-(θ * t⁻¹ ^ 3)),
        Rat.mul_one N, Rat.mul_neg N (θ * t⁻¹ ^ 3)]
  have h2 : N * (θ * t⁻¹ ^ 3) = θ * N * t⁻¹ ^ 3 := by
    rw [← Rat.mul_assoc N θ (t⁻¹ ^ 3), Rat.mul_comm N θ]
  rw [h1, h2, ← Rat.sub_eq_add_neg N (θ * N * t⁻¹ ^ 3)]
  exact hdir

end LOanalytic

#print axioms LOanalytic.psi_nonneg
#print axioms LOanalytic.psi_eq_zero_of_single
#print axioms LOanalytic.psiFn_nonneg
#print axioms LOanalytic.psiFn_eq_zero_of_single
#print axioms LOanalytic.constant_p_breaks_nonneg
#print axioms LOanalytic.pointwise_max_control
#print axioms LOanalytic.corner_min
#print axioms LOanalytic.corner_min_on_grid
#print axioms LOanalytic.lsum_map_le_of_antitone
#print axioms LOanalytic.right_endpoint_instance
#print axioms LOanalytic.lsum_zipWith_nonneg
#print axioms LOanalytic.f2_monotone_left
#print axioms LOanalytic.f2_monotone_right
#print axioms LOanalytic.pos_convex
#print axioms LOanalytic.mul_self_nonneg
#print axioms LOanalytic.sq_add
#print axioms LOanalytic.mul_mul_mul
#print axioms LOanalytic.add_one_sub
#print axioms LOanalytic.amgm
#print axioms LOanalytic.sq_convex_nonneg
#print axioms LOanalytic.lin_arg
#print axioms LOanalytic.f2_convex

#print axioms LOanalytic.mul_div_cancel'
#print axioms LOanalytic.all_zero_of_lsum_zero
#print axioms LOanalytic.convex_scaled_of_convex
#print axioms LOanalytic.jensen_scaled
#print axioms LOanalytic.jensen_list
#print axioms LOanalytic.jensen_dir
#print axioms LOanalytic.g1_convex
#print axioms LOanalytic.f2_jensen_pair

#print axioms LOanalytic.layerSum_swap
#print axioms LOanalytic.layerSum_antitone
#print axioms LOanalytic.lsum_zipWith_sub_telescope
#print axioms LOanalytic.cor_LP_dir
#print axioms LOanalytic.layerSum_two_layers

#print axioms LOanalytic.wsum_le_wsum_of_pw
#print axioms LOanalytic.one_le_inv
#print axioms LOanalytic.one_le_pow_of_one_le
#print axioms LOanalytic.turan_tail_dir
#print axioms LOanalytic.turan_alpha_max_ge_half
#print axioms LOanalytic.turan_tail_bound
