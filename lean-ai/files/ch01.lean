import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第1章　AI は証明を「それらしく」書く
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch01

example : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by norm_num

example (a b : ℝ) (h : a = b) : a - b = 0 := by
  linarith

example (a b c : ℝ) (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  mul_right_cancel₀ hc h

example : ¬ ∀ x : ℝ, x ^ 2 = x → x = 1 := by
  intro h
  have h0 := h 0 (by norm_num)
  norm_num at h0

example (x : ℝ) (h : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have h2 : x * (x - 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact h3
  · right; linarith

example (x : ℝ) (hx : x ≠ 0) (h : x ^ 2 = x) : x = 1 := by
  have h2 : x * (x - 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hx
  · linarith

end Ch01
