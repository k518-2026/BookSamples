import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第16章　高等学校の証明で
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch16

example : ¬ ∀ a b : ℝ, (a + b) / 2 ≥ Real.sqrt (a * b) := by
  intro h
  have := h (-1) (-1)
  norm_num at this

theorem am_gm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 ≥ Real.sqrt (a * b) := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
    Real.sq_sqrt ha, Real.sq_sqrt hb]

#eval (List.range 8).map (fun n => (n, n ^ 2, 2 ^ n))

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem sq_le_two_pow_ai (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ]
    nlinarith [ih]
-/

theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

end Ch16
