import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第10章　Lean の中の自動化（AI ではないもの）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch10

example (a b : ℕ) : a + b = b + a := by exact?

example (a : ℝ) (ha : 0 ≤ a) : Real.sqrt a * Real.sqrt a = a := by exact?

example (n : ℕ) : n + 0 = n := by simp?

example (p q : Prop) (hp : p) (hq : q) : q ∧ p := by aesop

example (s t : Set ℕ) (x : ℕ) (h : x ∈ s ∩ t) : x ∈ t ∪ s := by aesop

example (a b c : ℕ) (h1 : a = b) (h2 : b + 1 = c) : a + 1 = c := by grind

-- 整数・自然数の 1 次式（割り切れるも含む）
example (x y : ℤ) (h1 : x < y) (h2 : y < x + 2) : y = x + 1 := by omega
example (n : ℕ) (h : 3 ∣ n) (h2 : 5 ∣ n) : 15 ∣ n := by omega

-- 実数の 2 次式：ヒントを渡す
example (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

-- 正であること
example (x : ℝ) (h : 0 < x) : 0 < x ^ 3 + x := by positivity

end Ch10
