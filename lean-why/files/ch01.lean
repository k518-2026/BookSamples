-- 『Lean はなぜ証明できるのか』第1章　Web 版 Lean を動かす：証明を機械に検査させるとは
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

inductive Signal where
  | red
  | green

def mustStop : Signal → Bool
  | .red => true
  | .green => false

example : mustStop .red = true := rfl

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example : mustStop .red = false := rfl
-/

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
def mustStop3 : Signal → Bool
  | .red => true
-/

#eval 2 + 2

example : 2 + 2 = 4 := rfl

theorem two_add_two : 2 + 2 = 4 := by decide

#check two_add_two
#print axioms two_add_two

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example : 2 + 2 = 5 := by decide
-/

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
inductive Signal2 where
  | red
  | yellow
  | green

def mustStop2 : Signal2 → Bool
  | .red => sorry
  | .yellow => sorry
  | .green => false
-/
