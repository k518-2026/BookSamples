-- 『Lean はなぜ証明できるのか』第28章　Lean にできること、できないこと
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def TooEasy (deathYear year : Nat) : Prop := True

example : TooEasy 1970 3000 := trivial

def Mistaken (deathYear year : Nat) : Prop := year ≤ deathYear + 7

instance (d y : Nat) : Decidable (Mistaken d y) :=
  inferInstanceAs (Decidable (y ≤ d + 7))

theorem mistaken_expired (d y l : Nat) (h : ¬ Mistaken d y) (hle : y ≤ l) :
    ¬ Mistaken d l := by
  unfold Mistaken at *
  omega

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : ¬ Mistaken 1970 2041 := by
  sorry
-/
