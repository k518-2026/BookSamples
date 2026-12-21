-- 『Lean はなぜ証明できるのか』第27章　整合性チェックの実際：おかしなルールを足すと何が起きるか
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def InForce (deathYear year : Nat) : Prop := year ≤ deathYear + 70

instance (d y : Nat) : Decidable (InForce d y) :=
  inferInstanceAs (Decidable (y ≤ d + 70))

axiom forever : ∀ d y : Nat, InForce d y

theorem contradiction : False := by
  have h1 := forever 1970 2041
  unfold InForce at h1
  omega

#print axioms contradiction

theorem anything : (1 : Nat) = 2 := False.elim contradiction

#print axioms anything

def Borrowable (age : Nat) (hasCard : Bool) : Prop := age ≥ 6 ∧ hasCard = true

axiom ruleA : ∀ (x : Nat), x > 5 → Borrowable x true

axiom ruleB : ∀ (x : Nat), x > 5 → ¬ Borrowable x true

theorem clash : False :=
  ruleB 6 (by decide) (ruleA 6 (by decide))

#print axioms clash

def Model : Prop :=
  ∃ f : Nat → Nat → Prop,
    (∀ d y, f d y ↔ y ≤ d + 70) ∧ ¬ f 1970 2041

example : Model := ⟨InForce, fun _ _ => Iff.rfl, by decide⟩

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
axiom allPositive : ∀ n : Nat, n > 0

theorem bad_zero : False := by
  have h := allPositive 0
  sorry
-/
