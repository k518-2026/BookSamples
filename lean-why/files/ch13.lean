import Mathlib
-- 『Lean はなぜ証明できるのか』第13章　平方根と無理数
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#eval Float.sqrt 2
#eval (Float.sqrt 2) * (Float.sqrt 2) == 2

#check Real.sqrt

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
#eval Real.sqrt 2
-/

#print Real

#check @Real.sq_sqrt
#check @Real.sqrt_nonneg

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

#print axioms sqrt_two_sq

example : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)

example (x : ℝ) : Real.sqrt (x ^ 2) = |x| := Real.sqrt_sq_eq_abs x

#print Irrational

#check irrational_sqrt_two

#print axioms irrational_sqrt_two

theorem sqrt_two_ne_q (q : ℚ) : Real.sqrt 2 ≠ q := by
  intro h
  exact irrational_sqrt_two ⟨q, h.symm⟩

example : ¬ ((3 / 2 : ℚ) ^ 2 = 2) := by norm_num

example : ((17 / 12 : ℚ) ^ 2) - 2 = 1 / 144 := by norm_num

example : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

example : Real.sqrt 2 < 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  nlinarith

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : Real.sqrt 2 ≠ 3 / 2 := by
  intro h
  sorry
-/
