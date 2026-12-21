import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第8章　定義のずれ
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch08

def IsPrime (n : ℕ) : Prop :=
  ∀ d, d ∣ n → d = 1 ∨ d = n

example : IsPrime 1 := by
  intro d hd
  left
  exact Nat.dvd_one.mp hd

example : ¬ Nat.Prime 1 := Nat.not_prime_one

#check Nat.prime_def

def IsPrime' (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem isPrime'_iff (n : ℕ) : IsPrime' n ↔ Nat.Prime n :=
  Nat.prime_def.symm

def MyLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∃ ε > 0, ∀ n, |a n - L| < ε

example : MyLim (fun n => (-1 : ℝ) ^ n) 0 := by
  refine ⟨2, by norm_num, fun n => ?_⟩
  simp [abs_pow]

example : MyLim (fun n => (-1 : ℝ) ^ n) 1 := by
  refine ⟨3, by norm_num, fun n => ?_⟩
  dsimp only
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

#check @Metric.tendsto_atTop

end Ch08
