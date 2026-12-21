import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第14章　Lean を自分で動かす AI
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch14

theorem ai_result (x : ℝ) (h : x ^ 2 = 4) (hx : 0 < x) : x = 2 := by
  nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]

example : ∀ x : ℝ, x ^ 2 = 4 → 0 < x → x = 2 := ai_result

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem ai_result_weak (x : ℝ) (h : x ^ 2 = 4) (hx : 1 < x) : x = 2 := by
  nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]

example : ∀ x : ℝ, x ^ 2 = 4 → 0 < x → x = 2 := ai_result_weak
-/

end Ch14
