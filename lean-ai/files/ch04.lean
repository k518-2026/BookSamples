import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第4章　証明の穴を見つける
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch04

theorem helper (n : ℕ) : n ≤ n ^ 2 := by
  sorry

theorem main_thm (n : ℕ) : 2 * n ≤ n ^ 2 + n := by
  have h := helper n
  omega

#print axioms main_thm

theorem helper' (n : ℕ) : n ≤ n ^ 2 :=
  Nat.le_self_pow (by norm_num) n

theorem main_thm' (n : ℕ) : 2 * n ≤ n ^ 2 + n := by
  have h := helper' n
  omega

#print axioms main_thm'

theorem with_admit : 1 + 1 = 3 := by
  admit

axiom key_fact : ∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)

theorem euler_prime (n : ℕ) : Nat.Prime (n ^ 2 + n + 41) :=
  key_fact n

theorem oops : False := by
  have h := euler_prime 40
  norm_num at h

#print axioms oops

theorem big_prime : Nat.Prime 1000003 := by native_decide

#print axioms big_prime

theorem big_prime' : Nat.Prime 1000003 := by norm_num

#print axioms big_prime'

end Ch04
