-- 『Lean はなぜ証明できるのか』第3章　型と項：数を種類で分ける
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#check 3
#check (3 : Int)
#check 3.5
#check "abc"
#check true

#eval (5 : Nat) - 8
#eval (5 : Int) - 8

#check ((3 : Nat) : Int)

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
#check (3 : Nat) + "abc"
-/

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example : Nat := "abc"
-/

#check Nat
#check Type

#check fun (n : Nat) => n + 1

def f (n : Nat) : Nat := n + 1
#check f
#check f 3
#eval f 3

#check 2 + 2 = 4
#check (2 + 2 = 5)

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
def area (w h : Nat) : Nat := w * h
#check area
#eval area 3 4

def perimeter (w h : Nat) : Nat := sorry
#eval perimeter 3 4
-/
