import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第19章　授業と評価で使う（教員向け）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch19

-- 課題1：整数 n が偶数ならば、n の2乗も偶数であることを示せ。
-- sorry の部分を証明に置き換えて提出すること。命題の行は変えないこと。
theorem task1 (n : ℤ) (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k ^ 2, by rw [hk]; ring⟩

example : ∀ n : ℤ, Even n → Even (n ^ 2) := task1
#print axioms task1

end Ch19
