-- 『Lean はなぜ証明できるのか』第2章　定義・公理・定理：数学のルールブックを Lean はどう読むか
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def double (n : Nat) : Nat := n + n

example : double 3 = 6 := rfl

#reduce double 3
#print double

theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double
  omega

#check double_eq
#print double_eq
#print axioms double_eq

#print propext
#print Classical.choice
#print Quot.sound

#print axioms Classical.em

axiom fact1 : double 1 = 5

theorem uses_fact1 : double 1 = 5 := fact1
#print axioms uses_fact1

theorem silly : False := by
  have h : double 1 = 2 := rfl
  rw [fact1] at h
  exact absurd h (by decide)
#print axioms silly

example (P : Prop) (h1 h2 : P) : h1 = h2 := rfl

#check @Nat.rec

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
def triple (n : Nat) : Nat := sorry

theorem triple_eq (n : Nat) : triple n = 3 * n := by
  sorry
-/
