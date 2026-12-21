import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第15章　問題文を Lean の命題にする（形式化）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch15

example : ∃ m n : ℤ, Odd m ∧ Odd n ∧ Even (m + n) :=
  ⟨1, 1, by decide, by decide, by decide⟩

theorem odd_add_odd (m n : ℤ) (hm : Odd m) (hn : Odd n) : Even (m + n) :=
  Odd.add_odd hm hn

end Ch15
