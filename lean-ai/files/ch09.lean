import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第9章　命題を日本語に戻して読む
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch09

-- 連続する2つの整数の積は偶数
theorem consecutive_even (n : ℕ) (h : 1 ≤ n) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

#check @consecutive_even

theorem consecutive_even_int (n : ℤ) : 2 ∣ n * (n + 1) :=
  even_iff_two_dvd.mp (Int.even_mul_succ_self n)

#check @consecutive_even_int

#eval (-3 : ℤ) * (-3 + 1)
#eval (-3 : ℤ) * (-3 + 1) % 2

end Ch09
