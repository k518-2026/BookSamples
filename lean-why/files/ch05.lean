-- 『Lean はなぜ証明できるのか』第5章　カーネルと tactic：誰のどの部分を信用するか
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

theorem add_comm1 (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem add_comm2 (a b : Nat) : a + b = b + a := by
  omega

theorem add_comm3 (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => simp
  | succ k ih => omega

#print axioms add_comm1
#print axioms add_comm2
#print axioms add_comm3

#print add_comm1
#print add_comm2

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · trace_state
    exact hp
  · exact hq

example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  trace_state
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

example : 2 + 2 = 4 := by show_term decide

theorem unfinished : 2 + 2 = 5 := by sorry
#print axioms unfinished

theorem finished : 2 + 2 = 4 := by decide
#print axioms finished

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  sorry
-/
