-- 『Lean はなぜ証明できるのか』第8章　引き算とわり算の落とし穴
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#eval (5 : Nat) - 8
#eval (5 : Int) - 8

example : ¬ ((0 : Nat) - 1 + 1 = 0) := by decide

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example : ∀ a b : Nat, a - b + b = a := by
  intro a b
  omega
-/

theorem sub_add_ok (m n : Nat) (h : m ≤ n) : n - m + m = n := Nat.sub_add_cancel h

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega

#check @Nat.sub_add_cancel

#eval (10 : Nat) / 3
#eval (10 : Nat) % 3
#eval (1 : Nat) / 2

theorem div_add_mod_ex (a b : Nat) : b * (a / b) + a % b = a := Nat.div_add_mod a b

example : (10 : Nat) / 3 * 3 + 10 % 3 = 10 := by decide

#eval (10 : Nat) / 0

example (a : Nat) : a / 0 = 0 := Nat.div_zero a
example : 10 / 0 = 0 := rfl

example : ¬ ((0 : Nat) / 0 = 1) := by decide

#check @Nat.div_self

#eval (7 : Int) / (-2)
#eval (-7 : Int) / 2
#eval (-7 : Int) % 2

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
theorem sub_self_ex (a : Nat) : a - a = 0 := by
  sorry
-/
