import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第11章　チャットの AI への頼み方
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch11

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem sq_sqrt' (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ 2) = x :=
  Real.sqrt_sq_of_nonneg hx
-/

#check @Real.sqrt_sq

theorem sq_sqrt' (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ 2) = x :=
  Real.sqrt_sq hx

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt
-/

example (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h

end Ch11
