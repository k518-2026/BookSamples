import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第3部の練習問題
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace PracticePart3

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a b : ℕ) (h : a < b) : a + 1 ≤ b := Nat.add_one_le_of_lt_strict h
-/

open Finset in
theorem odd_sum_skel (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  sorry

theorem nat_ver (m n : ℕ) (hm : Odd m) (hn : Odd n) : Even (m + n) :=
  Odd.add_odd hm hn

end PracticePart3
