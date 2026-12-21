import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第12章　エラーを AI に返す
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch12

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (x : ℝ) (h : x ^ 2 = 4) (hx : 0 < x) : x = 2 := by
  linarith
-/

example (x : ℝ) (h : x ^ 2 = 4) (hx : 0 < x) : x = 2 := by
  nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]

example (x : ℝ) (h : x ^ 2 = 4) (hx : 0 < x) : x = 2 := by
  have h2 : (x - 2) * (x + 2) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · linarith

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (n : ℕ) : n * 2 = n + n := by
  rw [Nat.mul_comm]
-/

example (n : ℕ) : n * 2 = n + n := by
  omega

end Ch12
