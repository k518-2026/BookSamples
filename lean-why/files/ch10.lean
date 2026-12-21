-- 『Lean はなぜ証明できるのか』第10章　等号と書き換え
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#print Eq

example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by rw [h]

example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  rw [← h]

example (a b : Nat) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h

#check @Eq.subst

example (a : Nat) : a + 0 = a := rfl

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a : Nat) : 0 + a = a := rfl
-/

example (a : Nat) : 0 + a = a := by simp

example (a b c : Nat) (h1 : a = b) (h2 : b + 0 = c) : a = c := by
  calc a = b := h1
    _ = b + 0 := rfl
    _ = c := h2

example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2

example (a b : Nat) (h : a = b) : b = a := h.symm

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a b : Nat) (h : a = b) : b + 1 = b + 1 := by
  rw [h]
-/

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (a b : Nat) (h : a = b) : a + 0 = b := by
  calc a + 0 = a := rfl
    _ = b := sorry
-/
