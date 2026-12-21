import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第2部の練習問題
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace PracticePart2

theorem lemma_a (n : ℕ) : n + n = 2 * n := by
  admit

theorem goal_a (n : ℕ) : (n + n) + 0 = 2 * n := by
  rw [Nat.add_zero]
  exact lemma_a n

theorem sq_gt_self (x : ℝ) (hx : 1 < x) : x ^ 2 > x := by
  nlinarith

theorem sub_one_add_one (n : ℕ) (h : 1 ≤ n) : n - 1 + 1 = n :=
  Nat.sub_add_cancel h

theorem sq_eq_one (x : ℝ) : x = 1 → x ^ 2 = 1 := by
  intro h
  rw [h]
  norm_num

def IsEven (n : ℕ) : Prop := ∃ k, n = 2 * k + 1

theorem bounded_like : ∀ n : ℕ, ∃ M : ℕ, n ≤ M :=
  fun n => ⟨n, le_refl n⟩

end PracticePart2
