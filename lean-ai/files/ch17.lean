import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第17章　ε-δ を AI に書かせる
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch17

def f (x : ℝ) : ℝ := 3 * x + 1

example (a : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε := by
  intro ε hε
  refine ⟨ε / 3, by positivity, fun x hx => ?_⟩
  unfold f
  rw [show 3 * x + 1 - (3 * a + 1) = 3 * (x - a) by ring, abs_mul]
  norm_num
  linarith

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε := by
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  unfold f
  rw [show 3 * x + 1 - (3 * a + 1) = 3 * (x - a) by ring, abs_mul]
  norm_num
  linarith
-/

example (a : ℝ) :
    ¬ ∃ δ > 0, ∀ ε > 0, ∀ x, |x - a| < δ → |f x - f a| < ε := by
  rintro ⟨δ, hδ, h⟩
  have := h (3 * (δ / 2)) (by positivity) (a + δ / 2)
    (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  unfold f at this
  rw [show 3 * (a + δ / 2) + 1 - (3 * a + 1) = 3 * (δ / 2) by ring,
    abs_of_pos (by positivity)] at this
  linarith

example : Continuous f := by
  unfold f
  fun_prop

end Ch17
