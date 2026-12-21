import Mathlib
-- 『Lean はなぜ証明できるのか』第18章　数列と総和
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#eval ∑ i ∈ Finset.range 5, i

theorem gauss2 (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

#print axioms gauss2

example : ∑ i ∈ Finset.range 101, i = 5050 := by decide

def seqA : ℕ → ℕ
  | 0 => 3
  | n + 1 => seqA n + 2

#eval (List.range 6).map seqA

theorem seqA_eq (n : ℕ) : seqA n = 3 + 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [seqA, ih]; ring

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval (List.range 10).map fib

theorem geom (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℕ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
theorem sum_sq (n : ℕ) :
    6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    sorry
-/
