import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第7章　量化子と「ならば」のずれ
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch07

example : ∀ n : ℕ, ∃ m, n < m :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

example : ¬ ∃ m : ℕ, ∀ n, n < m := by
  rintro ⟨m, hm⟩
  exact lt_irrefl m (hm m)

def ContAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε

def ContAtWrong (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ x, |x - a| < δ → |f x - f a| < ε

example : ContAt (fun x => 2 * x) 1 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
  simp only
  rw [show 2 * x - 2 * 1 = 2 * (x - 1) by ring, abs_mul]
  norm_num
  linarith

example : ¬ ContAtWrong (fun x => 2 * x) 1 := by
  rintro ⟨δ, hδ, h⟩
  have := h δ hδ (1 + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  simp only at this
  rw [show 2 * (1 + δ / 2) - 2 * 1 = δ by ring, abs_of_pos hδ] at this
  linarith

example (x : ℝ) : x = 2 → x ^ 2 = 4 := by
  intro h
  rw [h]
  norm_num

example : ¬ ∀ x : ℝ, x ^ 2 = 4 → x = 2 := by
  intro h
  have h1 := h (-2) (by norm_num)
  norm_num at h1

example : ∀ x : ℝ, x ^ 2 ≥ 0 := fun x => sq_nonneg x

example : ∃ x : ℝ, x ^ 2 ≥ 0 := ⟨0, by norm_num⟩

example : ∃ x : ℝ, x ^ 2 < 0 → x = 5 := ⟨0, by intro h; norm_num at h⟩

theorem sq_nonneg_all (x : ℝ) : x ^ 2 ≥ 0 := sq_nonneg x

#check sq_nonneg_all

end Ch07
