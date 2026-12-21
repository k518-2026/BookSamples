import Mathlib
-- 『Lean で学ぶ数学の証明』第3部　大学1年の数学（第16〜20章）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Part3


-- ======== 第16章　集合と写像 ========

theorem inj_lin : Function.Injective (fun x : ℝ => 2 * x + 1) := by
  intro a b h
  simp only at h
  linarith

theorem surj_lin : Function.Surjective (fun x : ℝ => 2 * x + 1) := by
  intro y
  refine ⟨(y - 1) / 2, ?_⟩
  show 2 * ((y - 1) / 2) + 1 = y
  ring

theorem not_inj_sq : ¬ Function.Injective (fun x : ℝ => x ^ 2) := by
  intro h
  have h2 : (1 : ℝ) = -1 := h (by norm_num : (1 : ℝ) ^ 2 = (-1) ^ 2)
  norm_num at h2

theorem not_surj_sq : ¬ Function.Surjective (fun x : ℝ => x ^ 2) := by
  intro h
  obtain ⟨x, hx⟩ := h (-1)
  simp only at hx
  nlinarith [sq_nonneg x]

theorem comp_inj {α β γ : Type} (f : α → β) (g : β → γ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro a b h
  apply hf
  apply hg
  exact h

theorem comp_surj {α β γ : Type} (f : α → β) (g : β → γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, by simp [hx, hy]⟩

theorem image_union_ex {α β : Type} (f : α → β) (A B : Set α) :
    f '' (A ∪ B) = f '' A ∪ f '' B := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · left
      exact ⟨x, hx, rfl⟩
    · right
      exact ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem preimage_inter_ex {α β : Type} (f : α → β) (A B : Set β) :
    f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B := by
  ext x
  rfl

theorem sub_trans_ex {α : Type} (A B C : Set α)
    (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact h2 (h1 hx)

theorem inv_of_bij {α β : Type} (f : α → β) (hf : Function.Bijective f) :
    ∃ g : β → α, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  obtain ⟨hinj, hsurj⟩ := hf
  refine ⟨fun y => (hsurj y).choose, ?_, ?_⟩
  · intro x
    apply hinj
    exact (hsurj (f x)).choose_spec
  · intro y
    exact (hsurj y).choose_spec

theorem pigeonhole_ex (f : Fin 5 → Fin 4) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  have h := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i, j, hij, hf⟩ := h
  exact ⟨i, j, hij, hf⟩

theorem cantor_ex (α : Type) : ¬ ∃ f : α → Set α, Function.Surjective f := by
  rintro ⟨f, hf⟩
  exact Function.cantor_surjective f hf

theorem preimage_compl_ex {α β : Type} (f : α → β) (B : Set β) :
    f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ := by
  ext x
  rfl

theorem image_subset_ex {α β : Type} (f : α → β) (A B : Set α)
    (h : A ⊆ B) : f '' A ⊆ f '' B := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩


-- ======== 第17章　同値関係と順序 ========

theorem mod3_equiv : Equivalence (fun a b : ℤ => 3 ∣ a - b) := by
  constructor
  · intro a
    simp
  · intro a b h
    obtain ⟨k, hk⟩ := h
    exact ⟨-k, by linarith⟩
  · intro a b c h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    exact ⟨k + l, by linarith⟩

theorem dvd_refl_ex (n : ℕ) : n ∣ n := dvd_refl n

theorem dvd_antisymm_ex (m n : ℕ) (h1 : m ∣ n) (h2 : n ∣ m) :
    m = n :=
  Nat.dvd_antisymm h1 h2

theorem subset_antisymm_ex {α : Type} (A B : Set α)
    (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  Set.Subset.antisymm h1 h2

theorem total_order_ex (a b : ℝ) : a ≤ b ∨ b ≤ a := by
  exact le_total a b

theorem upper_bound_ex : (1 : ℝ) ∈ upperBounds {x : ℝ | x < 1} := by
  intro x hx
  exact le_of_lt hx

theorem lub_ex : IsLUB (Set.Iio (1 : ℝ)) 1 := by
  exact isLUB_Iio

theorem is_least_ex : IsLeast {n : ℕ | 3 ≤ n} 3 := by
  constructor
  · show 3 ≤ 3
    exact le_refl 3
  · intro n hn
    exact hn

theorem maximal_ex : IsGreatest {x : ℝ | x ≤ 1} 1 := by
  constructor
  · show (1 : ℝ) ≤ 1
    exact le_refl 1
  · intro x hx
    exact hx

theorem well_order_ex (S : Set ℕ) (h : S.Nonempty) :
    ∃ m ∈ S, ∀ n ∈ S, m ≤ n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun n hn => Nat.find_min' h hn⟩


-- ======== 第18章　実数と数列の極限（ε-N 論法） ========

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

theorem const_conv (c : ℝ) : ConvergesTo (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  simpa using hε

theorem inv_conv :
    ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
  have h2 : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hpos]
  linarith

theorem add_conv (a b : ℕ → ℝ) (L M : ℝ)
    (ha : ConvergesTo a L) (hb : ConvergesTo b M) :
    ConvergesTo (fun n => a n + b n) (L + M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e₁ := h₁ n (le_trans (le_max_left _ _) hn)
  have e₂ := h₂ n (le_trans (le_max_right _ _) hn)
  calc |a n + b n - (L + M)|
      = |(a n - L) + (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add e₁ e₂
    _ = ε := by ring

theorem limit_unique (a : ℕ → ℝ) (L M : ℝ)
    (ha : ConvergesTo a L) (hb : ConvergesTo a M) : L = M := by
  by_contra hne
  have hpos : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N₁, h₁⟩ := ha (|L - M| / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hb (|L - M| / 2) (by positivity)
  have e₁ := h₁ (max N₁ N₂) (le_max_left _ _)
  have e₂ := h₂ (max N₁ N₂) (le_max_right _ _)
  have tri : |L - M| ≤ |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| := by
    calc |L - M| = |-(a (max N₁ N₂) - L) + (a (max N₁ N₂) - M)| := by ring_nf
      _ ≤ |-(a (max N₁ N₂) - L)| + |a (max N₁ N₂) - M| := abs_add_le _ _
      _ = |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| := by rw [abs_neg]
  linarith

theorem conv_iff_tendsto (a : ℕ → ℝ) (L : ℝ) :
    Filter.Tendsto a Filter.atTop (nhds L) ↔ ConvergesTo a L := by
  rw [Metric.tendsto_atTop]
  simp only [ConvergesTo, Real.dist_eq, ge_iff_le, gt_iff_lt]

theorem inv_tendsto :
    Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem alt_not_conv (L : ℝ) :
    ¬ ConvergesTo (fun n : ℕ => (-1 : ℝ) ^ n) L := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  have e1 : ((-1 : ℝ)) ^ (2 * N) = 1 := by
    rw [pow_mul]
    norm_num
  have e2 : ((-1 : ℝ)) ^ (2 * N + 1) = -1 := by
    rw [pow_succ, e1]
    norm_num
  simp only [e1, e2] at h1 h2
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem const_mul_conv (a : ℕ → ℝ) (L k : ℝ) (ha : ConvergesTo a L) :
    ConvergesTo (fun n => k * a n) (k * L) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / (|k| + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hk : 0 < |k| + 1 := by positivity
  have e : |k * a n - k * L| = |k| * |a n - L| := by
    rw [← abs_mul]
    ring_nf
  rw [e]
  have h2 : |a n - L| * (|k| + 1) < ε := (lt_div_iff₀ hk).mp h
  nlinarith [abs_nonneg k, abs_nonneg (a n - L)]

theorem tendsto_mul_ex (a b : ℕ → ℝ) (L M : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds L))
    (hb : Filter.Tendsto b Filter.atTop (nhds M)) :
    Filter.Tendsto (fun n => a n * b n) Filter.atTop (nhds (L * M)) := by
  exact ha.mul hb

theorem squeeze_ex (a b c : ℕ → ℝ) (L : ℝ)
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : ConvergesTo a L) (hc : ConvergesTo c L) :
    ConvergesTo b L := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha ε hε
  obtain ⟨N₂, h₂⟩ := hc ε hε
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e₁ := h₁ n (le_trans (le_max_left _ _) hn)
  have e₂ := h₂ n (le_trans (le_max_right _ _) hn)
  rw [abs_lt] at e₁ e₂ ⊢
  constructor <;> linarith [hab n, hbc n, e₁.1, e₂.2]

theorem monotone_bdd_conv (a : ℕ → ℝ) (hm : Monotone a)
    (hb : BddAbove (Set.range a)) :
    Filter.Tendsto a Filter.atTop (nhds (⨆ n, a n)) := by
  exact tendsto_atTop_ciSup hm hb


-- ======== 第19章　関数の極限と連続性（ε-δ 論法） ========

def ContAt (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - c| < δ → |f x - f c| < ε

theorem cont_lin (c : ℝ) : ContAt (fun x => 2 * x + 1) c := by
  intro ε hε
  refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
  have e : |2 * x + 1 - (2 * c + 1)| = 2 * |x - c| := by
    rw [show 2 * x + 1 - (2 * c + 1) = 2 * (x - c) by ring, abs_mul]
    norm_num
  rw [e]
  linarith

theorem cont_sq (c : ℝ) : ContAt (fun x => x ^ 2) c := by
  intro ε hε
  have hk : 0 < 2 * |c| + 1 := by positivity
  refine ⟨min 1 (ε / (2 * |c| + 1)), by positivity, fun x hx => ?_⟩
  have h1 : |x - c| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - c| < ε / (2 * |c| + 1) :=
    lt_of_lt_of_le hx (min_le_right _ _)
  have h3 : |x - c| * (2 * |c| + 1) < ε := (lt_div_iff₀ hk).mp h2
  have hx' : |x| < |c| + 1 := by
    calc |x| = |(x - c) + c| := by ring_nf
      _ ≤ |x - c| + |c| := abs_add_le _ _
      _ < |c| + 1 := by linarith
  have hsum : |x + c| ≤ 2 * |c| + 1 := by
    calc |x + c| ≤ |x| + |c| := abs_add_le _ _
      _ ≤ 2 * |c| + 1 := by linarith
  show |x ^ 2 - c ^ 2| < ε
  calc |x ^ 2 - c ^ 2| = |x - c| * |x + c| := by
        rw [← abs_mul]
        ring_nf
    _ ≤ |x - c| * (2 * |c| + 1) := by
        apply mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ < ε := h3

theorem cont_mathlib : Continuous (fun x : ℝ => x ^ 2 + 2 * x) := by
  fun_prop

theorem ivt_ex : ∃ c ∈ Set.Icc (0 : ℝ) 1, c ^ 3 + c - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 + x - 1) (Set.Icc 0 1) := by
    fun_prop
  have h := intermediate_value_Icc (zero_le_one' ℝ) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 + x - 1) 0)
      ((fun x : ℝ => x ^ 3 + x - 1) 1) := by
    simp only [Set.mem_Icc]
    constructor <;> norm_num
  obtain ⟨c, hc1, hc2⟩ := h h0
  exact ⟨c, hc1, hc2⟩

theorem cont_add (f g : ℝ → ℝ) (c : ℝ) (hf : ContAt f c) (hg : ContAt g c) :
    ContAt (fun x => f x + g x) c := by
  intro ε hε
  obtain ⟨d₁, hd₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨d₂, hd₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun x hx => ?_⟩
  have e₁ := h₁ x (lt_of_lt_of_le hx (min_le_left _ _))
  have e₂ := h₂ x (lt_of_lt_of_le hx (min_le_right _ _))
  show |f x + g x - (f c + g c)| < ε
  calc |f x + g x - (f c + g c)| = |(f x - f c) + (g x - g c)| := by ring_nf
    _ ≤ |f x - f c| + |g x - g c| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add e₁ e₂
    _ = ε := by ring

theorem step_not_cont :
    ¬ ContAt (fun x : ℝ => if x < 0 then 0 else 1) 0 := by
  intro h
  obtain ⟨δ, hδ, hx⟩ := h (1 / 2) (by norm_num)
  have hneg : (-δ / 2 : ℝ) < 0 := by linarith
  have habs : |(-δ / 2 : ℝ) - 0| < δ := by
    rw [sub_zero, abs_div, abs_neg, abs_of_pos hδ]
    norm_num
    linarith
  have := hx (-δ / 2) habs
  simp [hneg] at this
  norm_num at this

theorem contAt_iff (f : ℝ → ℝ) (c : ℝ) :
    ContAt f c ↔ ContinuousAt f c := by
  rw [Metric.continuousAt_iff]
  simp [ContAt, Real.dist_eq]


-- ======== 第20章　微分 ========

theorem deriv_sq_ex (x : ℝ) : deriv (fun x : ℝ => x ^ 2) x = 2 * x := by
  simp

theorem has_deriv_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

theorem diff_quot (x h : ℝ) (hh : h ≠ 0) :
    ((x + h) ^ 2 - x ^ 2) / h = 2 * x + h := by
  field_simp
  ring

theorem deriv_cube_add (x : ℝ) :
    deriv (fun x : ℝ => x ^ 3 + x) x = 3 * x ^ 2 + 1 := by
  simp

theorem product_rule (x : ℝ) :
    deriv (fun x : ℝ => x ^ 2 * Real.exp x) x
      = (2 * x + x ^ 2) * Real.exp x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := has_deriv_sq x
  have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 2 * Real.exp x)
      (2 * x * Real.exp x + x ^ 2 * Real.exp x) x := h1.mul h2
  rw [h3.deriv]
  ring

theorem mono_ex : Monotone (fun x : ℝ => x ^ 3 + x) := by
  apply monotone_of_deriv_nonneg
  · fun_prop
  · intro x
    rw [deriv_cube_add]
    positivity

theorem chain_ex (x : ℝ) :
    deriv (fun x : ℝ => Real.exp (x ^ 2)) x = 2 * x * Real.exp (x ^ 2) := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 := (Real.hasDerivAt_exp (x ^ 2)).comp x h
  rw [show (fun x : ℝ => Real.exp (x ^ 2)) = Real.exp ∘ (fun x : ℝ => x ^ 2) from rfl,
    h2.deriv]
  ring

theorem local_min_deriv (f : ℝ → ℝ) (x : ℝ) (hmin : IsLocalMin f x) :
    deriv f x = 0 := by
  exact hmin.deriv_eq_zero

theorem fermat_deriv : deriv (fun x : ℝ => x ^ 2) 0 = 0 := by
  simp

theorem rolle_ex (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hfab : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  exact exists_deriv_eq_zero hab hc hfab

theorem mvt_ex (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  exact exists_deriv_eq_slope f hab hc hd


-- ======== 第20章　20_ex3 ========

end Part3
