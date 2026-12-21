import Mathlib
-- 『Lean はなぜ証明できるのか』第11章　負の数と文字式
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#print Int

#eval Int.negSucc 2
#eval (-3 : Int) * (-2)

example : (-1 : Int) * (-1) = 1 := by decide

theorem neg_one_mul_neg_one' : (-1 : Int) * (-1) = 1 := by
  have h : (-1 : Int) * (1 + (-1)) = 0 := by simp
  rw [Int.mul_add] at h
  omega

#check @Int.neg_mul_neg

theorem expand_sq (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

#print axioms expand_sq

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a b : Int) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  ring
-/

#eval (fun a : Int => a * 2) 3
example : (fun a : Int => a * 2) 3 = 6 := rfl

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (a b : Int) : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by
  sorry
-/
