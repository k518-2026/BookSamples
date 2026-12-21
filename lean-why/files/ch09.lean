-- 『Lean はなぜ証明できるのか』第9章　分数と小数
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#eval (1 : Rat) / 2
#eval (1 : Rat) / 2 + 1 / 3

#print Rat

#eval (2 : Rat) / 4
#eval (1 : Rat) / 2 == 2 / 4
#eval (1 : Rat) / 2 == 1 / 3

structure Frac where
  num : Int
  den : Nat
  den_nz : den ≠ 0
  deriving DecidableEq, Repr

def Frac.same (a b : Frac) : Prop := a.num * b.den = b.num * a.den

example : Frac.same ⟨1, 2, by decide⟩ ⟨2, 4, by decide⟩ := by unfold Frac.same; decide

example : ¬ Frac.same ⟨1, 2, by decide⟩ ⟨1, 3, by decide⟩ := by unfold Frac.same; decide

example : (⟨1, 2, by decide⟩ : Frac) ≠ ⟨2, 4, by decide⟩ := by decide

#check @Quot.sound

#eval (0.1 + 0.2 : Float)
#eval (0.1 + 0.2 : Float) == 0.3

#eval (3 : Rat) / 4

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : Frac.same ⟨2, 3, by decide⟩ ⟨4, 6, by decide⟩ := by
  unfold Frac.same
  sorry
-/
