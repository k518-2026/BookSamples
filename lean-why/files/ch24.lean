-- 『Lean はなぜ証明できるのか』第24章　例題1 保護期間：期間の計算を証明で確かめる
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def InForce (deathYear year : Nat) : Prop := year ≤ deathYear + 70

instance (deathYear year : Nat) : Decidable (InForce deathYear year) :=
  inferInstanceAs (Decidable (year ≤ deathYear + 70))

example : InForce 1970 2040 := by decide
example : ¬ InForce 1970 2041 := by decide

theorem expired_stays_expired (deathYear year later : Nat)
    (h : ¬ InForce deathYear year) (hle : year ≤ later) :
    ¬ InForce deathYear later := by
  unfold InForce at *
  omega

def JointInForce (death1 death2 year : Nat) : Prop :=
  InForce (max death1 death2) year

theorem joint_not_shorter (a b t : Nat) (h : InForce a t) :
    JointInForce a b t := by
  unfold JointInForce InForce at *
  omega

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : InForce 2000 2070 := by sorry
example : ¬ InForce 2000 2071 := by sorry
-/

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
def GroupInForce (publishedYear year : Nat) : Prop := sorry

theorem group_same_shape (y t : Nat) :
    GroupInForce y t ↔ InForce y t := by
  sorry
-/
