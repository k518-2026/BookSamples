import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第2章　Lean が保証すること、保証しないこと
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch02

theorem fermat_like (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 1 + y ^ 1 ≠ z ^ 1 ∨ x + y = z := by
  by_cases h : x + y = z
  · right; exact h
  · left; simpa using h

theorem looks_done (a b : ℕ) : a - b + b = a := by
  sorry

#print axioms looks_done

theorem two_add_three : 2 + 3 = 5 := by norm_num

#print axioms two_add_three

theorem modus_ponens (A B : Prop) (hA : A) (hAB : A → B) : B := hAB hA

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem wrong (A B : Prop) (hA : A) (hAB : A → B) : A := hAB hA
-/

theorem modus_ponens' (A B : Prop) (hA : A) (hAB : A → B) : B := by
  apply hAB
  exact hA

#print modus_ponens'

#print axioms modus_ponens
#print axioms Nat.Prime.two_le
#print axioms irrational_sqrt_two

end Ch02
