import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第13章　証明を分けて頼む
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch13

open Finset in
theorem sum_formula_skel (n : ℕ) :
    2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => sorry
  | succ k ih =>
    have step : ∑ i ∈ range (k + 1 + 1), i
        = ∑ i ∈ range (k + 1), i + (k + 1) := sorry
    sorry

open Finset in
theorem sum_formula (n : ℕ) :
    2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have step : ∑ i ∈ range (k + 1 + 1), i
        = ∑ i ∈ range (k + 1), i + (k + 1) := sum_range_succ _ _
    rw [step, mul_add, ih]
    ring

#print axioms sum_formula

end Ch13
