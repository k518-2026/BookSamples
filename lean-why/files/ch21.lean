import Mathlib
-- 『Lean はなぜ証明できるのか』第21章　Mathlib の歩き方
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#check @mul_comm

#check @add_comm

#check @Nat.add_comm

example (a b : ℝ) : a * b = b * a := by exact?

example (a b : ℕ) (h : a ≤ b) : a < b + 1 := by exact?

example (a b : ℝ) : a + b = b + a := by apply?

example (a b : ℝ) (h : 0 ≤ a) (h2 : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  gcongr

example : (1 : ℝ) < 2 := by norm_num

example (x : ℝ) (h : 2 * x + 1 = 7) : x = 3 := by linarith

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

example (x : ℕ) (h : x < 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

example (f : ℕ → ℕ) (h : ∀ x, f x = x + 1) : f 2 = 3 := by simp [h]

#check @Finset.sum_comm

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (a b : ℝ) (h : a < b) : ¬ b ≤ a := by
  sorry
-/
