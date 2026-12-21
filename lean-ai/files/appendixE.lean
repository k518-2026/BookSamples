import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』付録E　練習問題の解答と解説
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace AppendixE

theorem lemma_a (n : ℕ) : n + n = 2 * n := by
  admit

theorem goal_a (n : ℕ) : (n + n) + 0 = 2 * n := by
  rw [Nat.add_zero]
  exact lemma_a n

#print axioms goal_a

example : ¬ ∀ x : ℝ, x ^ 2 > x := by
  intro h
  have := h (1/2)
  norm_num at this

example : (0 : ℕ) - 1 + 1 ≠ 0 := by decide

example (n : ℤ) : n - 1 + 1 = n := by ring

example : ¬ ∀ x : ℝ, x ^ 2 = 1 → x = 1 := by
  intro h
  have := h (-1) (by norm_num)
  norm_num at this

example (x : ℝ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have : (x - 1) * (x + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

def IsEven (n : ℕ) : Prop := ∃ k, n = 2 * k + 1

example : IsEven 3 := ⟨1, rfl⟩

example : ¬ IsEven 2 := by
  rintro ⟨k, hk⟩
  omega

example : ¬ ∃ M : ℕ, ∀ n : ℕ, n ≤ M := by
  rintro ⟨M, hM⟩
  have := hM (M + 1)
  omega

example (a b : ℕ) (h : a < b) : a + 1 ≤ b := by exact?

example (a b : ℕ) (h : a < b) : a + 1 ≤ b := Nat.succ_le_of_lt h

open Finset in
theorem odd_sum_skel' (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => sorry
  | succ k ih =>
    rw [sum_range_succ, ih]
    sorry

open Finset in
theorem odd_sum (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem nat_ver (m n : ℕ) (hm : Odd m) (hn : Odd n) : Even (m + n) :=
  Odd.add_odd hm hn

example : ∀ m n : ℤ, Odd m → Odd n → Even (m + n) := nat_ver
-/

theorem three_dvd_add (a b : ℤ) (ha : 3 ∣ a) (hb : 3 ∣ b) : 3 ∣ a + b :=
  dvd_add ha hb

example : ¬ ∀ a b : ℝ, a / b + b / a ≥ 2 := by
  intro h
  have := h 1 (-1)
  norm_num at this

theorem div_add_div_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a / b + b / a ≥ 2 := by
  have key : a / b + b / a - 2 = (a - b) ^ 2 / (a * b) := by
    field_simp
    ring
  have : (a - b) ^ 2 / (a * b) ≥ 0 := by positivity
  linarith

def g (x : ℝ) : ℝ := 2 * x

example (a : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |g x - g a| < ε := by
  intro ε hε
  refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
  unfold g
  rw [show 2 * x - 2 * a = 2 * (x - a) by ring, abs_mul]
  norm_num
  linarith

theorem comm_of_sq_one {G : Type*} [Group G]
    (h : ∀ x : G, x * x = 1) (a b : G) : a * b = b * a := by
  have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h x)
  calc a * b = (a * b)⁻¹ := (inv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv a, inv b]

theorem task2 (n : ℤ) (h : Odd n) : Odd (n ^ 2) := h.pow

example : ∀ n : ℤ, Odd n → Odd (n ^ 2) := task2
#print axioms task2

end AppendixE
