import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第6章　型の落とし穴
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch06

theorem looks_done (a b : ℕ) : a - b + b = a := by
  sorry

#eval (2 - 5 : ℕ)
#eval (2 - 5 + 5 : ℕ)

example : (2 : ℕ) - 5 + 5 ≠ 2 := by decide

example (a b : ℕ) (h : b ≤ a) : a - b + b = a := by
  exact Nat.sub_add_cancel h

example (a b : ℤ) : a - b + b = a := by
  ring

#eval (7 : ℕ) / 2
#eval (7 : ℚ) / 2

example (a b : ℚ) : 2 * ((a + b) / 2) = a + b := by
  ring

example : ¬ ∀ a b : ℕ, 2 * ((a + b) / 2) = a + b := by
  intro h
  have h1 := h 3 4
  norm_num at h1

#eval ((5 - 7 : ℕ) : ℤ)
#eval (5 - 7 : ℤ)

example : (1 : ℝ) / 0 = 0 := div_zero 1

example (x : ℝ) : x / x = 1 ∨ x = 0 := by
  by_cases hx : x = 0
  · right; exact hx
  · left; exact div_self hx

example (x : ℝ) : x / x * x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [div_self hx, one_mul]

example : Real.sqrt (-1) = 0 := by
  rw [Real.sqrt_eq_zero']
  norm_num

example : Real.log 0 = 0 := Real.log_zero

example (x : ℝ) : Real.sqrt (x ^ 2) = |x| := Real.sqrt_sq_eq_abs x

example (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx

end Ch06
