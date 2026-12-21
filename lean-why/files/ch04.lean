-- 『Lean はなぜ証明できるのか』第4章　命題も型、証明も値
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#check 2 + 2 = 4
#check (2 + 2 = 5)

theorem two_add_two : 2 + 2 = 4 := rfl
#check two_add_two

example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := hpq hp

example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R :=
  fun hp => hqr (hpq hp)

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩
example (P Q : Prop) (hp : P) : P ∨ Q := Or.inl hp
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩

example : ∃ n : Nat, n + 2 = 5 := ⟨3, rfl⟩
example : ∀ n : Nat, n + 0 = n := fun _ => rfl

#print And
#print Or

#print False

#print Not

example (P : Prop) (hp : P) (hnp : ¬ P) : False := hnp hp

example (P : Prop) (h : False) : P := h.elim

#check (2 < 3 : Prop)
#check (decide (2 < 3))
#eval decide (2 < 3)
#eval decide (2 = 5)

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := sorry
example : ∃ n : Nat, n + 3 = 10 := sorry
-/
