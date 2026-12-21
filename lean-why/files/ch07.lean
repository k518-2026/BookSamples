-- 『Lean はなぜ証明できるのか』第7章　「すべての n で成り立つ」を示す：数学的帰納法
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#check @Nat.rec

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 4
#eval sumTo 100

theorem sumTo_formula (n : Nat) : sumTo n * 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [Nat.add_mul, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

example (n : Nat) : sumTo n * 2 = n * (n + 1) := by
  induction n with
  | zero => trace_state; rfl
  | succ k ih =>
    trace_state
    simp only [sumTo]
    trace_state
    rw [Nat.add_mul, ih]
    trace_state
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

#print axioms sumTo_formula

theorem zero_add_rec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => by rw [Nat.add_succ, zero_add_rec n]

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem bad (n : Nat) : n = n + 1 := bad n
-/

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (n : Nat) : n + 0 = n := by
  induction n with
  | succ k ih => rfl
-/

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

theorem sumOdd_sq (n : Nat) : sumOdd n = n * n := by
  induction n with
  | zero => sorry
  | succ k ih =>
    simp only [sumOdd]
    sorry
-/
