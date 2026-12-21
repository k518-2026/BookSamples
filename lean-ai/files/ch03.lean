import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第3章　準備：環境と AI の3つの使い方
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch03



example (x : ℝ) (h : 2 * x + 1 = 7) : x = 3 := by
  linarith

#eval 2 ^ 10

end Ch03
