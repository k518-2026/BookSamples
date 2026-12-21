import Mathlib
-- 『Lean で学ぶ数学の証明』付録A
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace AppendixA


-- ======== 91_appA ========



example : (2 : ℝ) + 3 = 5 := by
  norm_num


-- ======== 91_appB ========


-- ======== 91_appC ========


-- ======== 91_appD ========

theorem ex1_1 (a : ℝ) : (a + 3) ^ 2 = a ^ 2 + 6 * a + 9 := by
  ring

theorem ex1_2 (x : ℝ) : x ^ 2 - 9 = (x + 3) * (x - 3) := by
  ring

theorem ex1_3 (x : ℝ) (h : 5 * x - 4 = 11) : x = 3 := by
  linarith

theorem ex1_4 (x y : ℝ) (h1 : x + 2 * y = 7) (h2 : x - y = 1) :
    x = 3 ∧ y = 2 := by
  constructor
  · linarith
  · linarith

theorem ex1_5 (x : ℝ) (h : x ^ 2 - 7 * x + 12 = 0) :
    x = 3 ∨ x = 4 := by
  have h2 : (x - 3) * (x - 4) = 0 := by
    calc (x - 3) * (x - 4) = x ^ 2 - 7 * x + 12 := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    linarith
  · right
    linarith

theorem ex1_6 (m n : ℤ) (hm : ∃ a, m = 2 * a) (hn : ∃ b, n = 2 * b + 1) :
    ∃ c, m + n = 2 * c + 1 := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a + b, by rw [ha, hb]; ring⟩

theorem ex1_7 (n : ℤ) :
    ∃ c, n + (n + 1) + (n + 2) + (n + 3) = 2 * c := by
  exact ⟨2 * n + 3, by ring⟩

theorem ex1_8 (a b : ℝ) (h : a < b) : a - 1 < b + 1 := by
  linarith

theorem ex1_9 : ¬ (∀ y : ℝ, y ^ 2 = 9 → y = 3) := by
  intro h
  have h2 : (-3 : ℝ) = 3 := h (-3) (by norm_num)
  norm_num at h2

theorem ex1_10 (a b c : ℝ) (h : a + b + c = 180)
    (ha : a = 2 * b) (hc : c = 3 * b) : b = 30 := by
  linarith

theorem ex1_11 (a b : ℝ) : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
  nlinarith [sq_nonneg (a - b)]

theorem ex1_12 (x : ℝ) (h : x < 1 ∨ x > 5) : x ^ 2 - 6 * x + 5 > 0 := by
  rcases h with h | h
  · nlinarith
  · nlinarith

theorem ex2_1 (a b : ℝ) :
    (a - b) ^ 3 = a ^ 3 - 3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3 := by
  ring

theorem ex2_2 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2 ≤ x / y + y / x := by
  have h : x / y + y / x - 2 = (x - y) ^ 2 / (x * y) := by
    field_simp
    ring
  have h2 : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
  linarith

theorem ex2_3 (x : ℝ) : -4 ≤ x ^ 2 - 6 * x + 5 := by
  nlinarith [sq_nonneg (x - 3)]

theorem ex2_4 (x : ℝ) (h : x ^ 2 - 5 * x + 4 < 0) : 1 < x ∧ x < 4 := by
  constructor
  · by_contra hx
    have hx' : x ≤ 1 := not_lt.mp hx
    nlinarith
  · by_contra hx
    have hx' : 4 ≤ x := not_lt.mp hx
    nlinarith

theorem ex2_5 : ¬ ∃ x : ℝ, x ^ 2 + 1 = 0 := by
  intro h
  obtain ⟨x, hx⟩ := h
  nlinarith [sq_nonneg x]

theorem ex2_6 (A B C : Set ℕ) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

theorem ex2_7 (n : ℤ) (h : Odd (n ^ 2)) : Odd n := by
  exact (Int.odd_pow' (by norm_num)).mp h

theorem ex2_8 (n : ℤ) : 3 ∣ n ^ 3 - n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    omega
  have key : (n ^ 3 - n) % 3 = ((n % 3) ^ 3 - n % 3) % 3 := by
    simp [pow_succ, Int.sub_emod, Int.mul_emod]
  rw [Int.dvd_iff_emod_eq_zero, key]
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem ex2_9 (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 : ℕ) ^ i + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (k + 1)]
    omega

theorem ex2_10 (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem ex2_11 (x : ℝ) : Real.log (x ^ 2) = 2 * Real.log x := by
  rw [Real.log_pow]
  norm_num

theorem ex2_12 (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  have h : Real.sin (2 * x) = Real.sin (x + x) := by ring_nf
  rw [h, Real.sin_add]
  ring

theorem ex2_13 : Nat.choose 6 3 = 20 := by
  decide

theorem ex2_14 (a : ℕ → ℝ) (h0 : a 0 = 0)
    (hs : ∀ n, a (n + 1) = a n + 2 * n + 1) :
    ∀ n : ℕ, a n = (n : ℝ) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih]
    push_cast
    ring

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def ContAt (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - c| < δ → |f x - f c| < ε

theorem ex3_1a : Function.Injective (fun x : ℝ => 3 * x - 2) := by
  intro a b h
  simp only at h
  linarith

theorem ex3_1b : Function.Surjective (fun x : ℝ => 3 * x - 2) := by
  intro y
  refine ⟨(y + 2) / 3, ?_⟩
  show 3 * ((y + 2) / 3) - 2 = y
  ring

theorem ex3_2 {α β γ : Type} (f : α → β) (g : β → γ)
    (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩

theorem ex3_3 {α β γ : Type} (f : α → β) (g : β → γ)
    (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  apply h
  simp [hab]

theorem ex3_4 {α β : Type} (f : α → β) (A B : Set β) :
    f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B := by
  ext x
  rfl

theorem ex3_5 {α β : Type} (f : α → β) (A B : Set α) :
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  rintro y ⟨x, ⟨hxA, hxB⟩, rfl⟩
  exact ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩

theorem ex3_6 : Equivalence (fun a b : ℤ => 5 ∣ a - b) := by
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

theorem ex3_7 : ConvergesTo (fun n : ℕ => 2 / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
  have h2 : 2 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hpos]
  linarith

theorem ex3_8 (a : ℕ → ℝ) (L : ℝ) (ha : ConvergesTo a L) :
    ConvergesTo (fun n => 2 * a n) (2 * L) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have e : |2 * a n - 2 * L| = 2 * |a n - L| := by
    rw [show 2 * a n - 2 * L = 2 * (a n - L) by ring, abs_mul]
    norm_num
  rw [e]
  linarith

theorem ex3_9 (c : ℝ) : ContAt (fun x => 3 * x - 1) c := by
  intro ε hε
  refine ⟨ε / 3, by positivity, fun x hx => ?_⟩
  have e : |3 * x - 1 - (3 * c - 1)| = 3 * |x - c| := by
    rw [show 3 * x - 1 - (3 * c - 1) = 3 * (x - c) by ring, abs_mul]
    norm_num
  rw [e]
  linarith

theorem ex3_10 (k c : ℝ) : ContAt (fun _ => k) c := by
  intro ε hε
  refine ⟨1, by norm_num, fun x _ => ?_⟩
  simpa using hε

theorem ex3_11 (x : ℝ) : deriv (fun x : ℝ => x ^ 3) x = 3 * x ^ 2 := by
  simp

theorem ex3_12 : Monotone (fun x : ℝ => 2 * x + Real.exp x) := by
  apply monotone_of_deriv_nonneg
  · fun_prop
  · intro x
    have h : HasDerivAt (fun x : ℝ => 2 * x + Real.exp x) (2 + Real.exp x) x := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact h1.add (Real.hasDerivAt_exp x)
    rw [h.deriv]
    positivity

theorem ex4_1 {G : Type} [Group G] (a b c : G) (h : a * b = a * c) :
    b = c := by
  calc b = a⁻¹ * (a * b) := by rw [inv_mul_cancel_left]
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = c := by rw [inv_mul_cancel_left]

theorem ex4_2 {G : Type} [Group G] (a : G) : (a⁻¹)⁻¹ = a := by
  exact inv_eq_of_mul_eq_one_right (inv_mul_cancel a)

theorem ex4_3 {G : Type} [Group G] (H : Subgroup G) (a b : G)
    (ha : a ∈ H) (hb : b ∈ H) : a * b⁻¹ ∈ H := by
  exact H.mul_mem ha (H.inv_mem hb)

theorem ex4_4 {G K : Type} [Group G] [Group K] (f : G →* K) (a b : G) :
    f (a * b⁻¹) = f a * (f b)⁻¹ := by
  rw [map_mul, map_inv]

theorem ex4_5 {G K : Type} [Group G] [Group K] (f : G →* K) (a : G)
    (ha : a ∈ f.ker) : a⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker] at *
  rw [map_inv, ha, inv_one]

theorem ex4_6 {R : Type} [Ring R] (a b : R) : (-a) * (-b) = a * b := by
  simp

theorem ex4_7 {K : Type} [Field K] (x y : K) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  exact mul_inv x y

theorem ex4_8 : (3 : ZMod 7) * 5 = 1 := by
  decide

theorem ex4_9 {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (u v : V) (hu : u ∈ W) (hv : v ∈ W) :
    u - v ∈ W := by
  exact W.sub_mem hu hv

theorem ex4_10 : Matrix.det !![(1 : ℝ), 2; 3, 4] = -2 := by
  rw [Matrix.det_fin_two_of]
  norm_num

theorem ex4_11 (f : ℝ → ℝ) (hf : Continuous f) : IsClosed (f ⁻¹' {0}) := by
  exact isClosed_singleton.preimage hf

theorem ex4_12 : IsOpen {x : ℝ | x > 2} := by
  exact isOpen_lt continuous_const continuous_id

theorem ex4_13 {X : Type} [TopologicalSpace X] (s t : Set X)
    (hs : IsCompact s) (ht : IsCompact t) : IsCompact (s ∪ t) := by
  exact hs.union ht

end AppendixA
