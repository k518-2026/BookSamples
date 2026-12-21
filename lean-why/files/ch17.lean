import Mathlib
-- 『Lean はなぜ証明できるのか』第17章　論理と集合
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

example (p q : Prop) (h : p ∧ q) : q := h.2

example (p q : Prop) (hp : p) : p ∨ q := Or.inl hp

example (p q : Prop) : p ∧ q → q ∧ p := fun ⟨a, b⟩ => ⟨b, a⟩

theorem nn_intro (p : Prop) (hp : p) : ¬ ¬ p := fun h => h hp

#print axioms nn_intro

example (p : Prop) : ¬ ¬ p → p := by
  intro h
  by_contra hn
  exact h hn

theorem nn_elim (p : Prop) : ¬ ¬ p → p := by
  intro h
  by_contra hn
  exact h hn

#print axioms nn_elim

theorem em_ (p : Prop) : p ∨ ¬ p := Classical.em p

#print axioms em_

#check @propext

#check @Classical.choice

#check @Quot.sound

example (p q : Prop) (h1 : p ↔ q) : p = q := propext h1

#print axioms funext

theorem and_comm' (p q : Prop) : p ∧ q ↔ q ∧ p := by
  constructor <;> (intro ⟨a, b⟩; exact ⟨b, a⟩)

#print axioms and_comm'

axiom bad : (1 : ℕ) = 2

theorem one_eq_two : (1 : ℕ) = 2 := bad

#print axioms one_eq_two

#print Set

example : (3 : ℕ) ∈ ({1, 2, 3} : Set ℕ) := by simp

example (A B : Set ℕ) : A ∩ B ⊆ A := fun x hx => hx.1

example (A B : Set ℕ) : A ∩ B = B ∩ A := by
  ext x
  constructor <;> (intro ⟨a, b⟩; exact ⟨b, a⟩)

#print Set.inter

example : ∃ n : ℕ, n * n = 49 := ⟨7, rfl⟩

example : ∀ n : ℕ, n + 0 = n := fun n => rfl

example : ¬ ∃ n : ℕ, n + 1 = 0 := by
  intro ⟨n, h⟩
  omega

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (p q : Prop) (h : p ∧ q) : p ∨ q := by
  sorry
-/
