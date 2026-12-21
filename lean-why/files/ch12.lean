import Mathlib
-- 『Lean はなぜ証明できるのか』第12章　方程式：「解く」とは何をすることか
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

example : 2 * (2 : Int) + 3 = 7 := by decide

example (x : Int) (h : 2 * x + 3 = 7) : x = 2 := by omega

example (x : Int) : 2 * x + 3 = 7 ↔ x = 2 := by omega

example (x : Int) (h : 2 * x + 3 = 7) : x = 2 := by
  have h1 : 2 * x = 4 := by omega
  omega

example (x : ℝ) (h : 2 * x + 3 = 7) : x = 2 := by linarith

#check @mul_eq_zero

example (x : Int) : x ^ 2 - 5 * x + 6 = 0 ↔ x = 2 ∨ x = 3 := by
  constructor
  · intro h
    have h1 : (x - 2) * (x - 3) = 0 := by ring_nf; ring_nf at h; linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> norm_num

example (x : Int) : ¬ (2 * x = 3) := by omega

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (x : Int) (h : 2 * x + 3 = 7) : x = 3 := by omega
-/

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (x : Int) (h : 3 * x = 6) : x = 2 := by
  sorry
-/
