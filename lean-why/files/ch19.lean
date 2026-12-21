import Mathlib
-- 『Lean はなぜ証明できるのか』第19章　指数・対数・三角関数
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

example : (2 : ℝ) ^ 3 = 8 := by norm_num

example (a : ℝ) (m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := pow_add a m n

example : (2 : ℝ) ^ (0 : ℕ) = 1 := pow_zero 2

example (a : ℝ) : a ^ (-1 : ℤ) = 1 / a := by simp

#check Real.exp

#print Real.exp

#print Complex.exp

#check @Real.exp_add

example (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y := Real.exp_add x y

#check Real.log

#check @Real.log_mul

#check @Real.exp_log

example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log (x * y) = Real.log x + Real.log y := by
  rw [Real.log_mul hx.ne' hy.ne']

example : Real.log (-1) = Real.log 1 := by simp

#check Real.log_neg_eq_log

#print Real.sin

#print Real.cos

example (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x

example : Real.sin 0 = 0 := Real.sin_zero

example : Real.cos Real.pi = -1 := Real.cos_pi

example (x y : ℝ) :
    Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y :=
  Real.sin_add x y

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : Real.log 1 = 0 := by
  sorry
-/
