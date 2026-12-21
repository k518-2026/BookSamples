-- 『Lean はなぜ証明できるのか』第22章　なぜ法律に Lean か
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def Borrowable (age : Nat) (hasCard : Bool) : Prop :=
  age ≥ 6 ∧ hasCard = true

instance (a : Nat) (c : Bool) : Decidable (Borrowable a c) :=
  inferInstanceAs (Decidable (a ≥ 6 ∧ c = true))

example : Borrowable 10 true := by decide

example : ¬ Borrowable 10 false := by decide

example : ¬ Borrowable 5 true := by decide

def CanCopy (isPrivate : Bool) (isException : Bool) : Prop :=
  isPrivate = true ∧ isException = false

instance (p e : Bool) : Decidable (CanCopy p e) :=
  inferInstanceAs (Decidable (p = true ∧ e = false))

example : CanCopy true false := by decide

example : ¬ CanCopy true true := by decide

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
def Allowed (age : Nat) (consent : Bool) : Prop := sorry

example : Allowed 12 true := by sorry
example : ¬ Allowed 11 true := by sorry
-/
