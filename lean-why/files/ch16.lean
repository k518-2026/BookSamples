import Mathlib
-- 『Lean はなぜ証明できるのか』第16章　確率とデータ
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#eval (Finset.range 6)
#eval (Finset.range 6).filter (fun n => n % 2 = 0)

example : ((Finset.range 6).filter (fun n => n % 2 = 0)).card = 3 := by decide

def prob {α : Type} [Fintype α] (A : α → Prop) [DecidablePred A] : ℚ :=
  ((Finset.univ.filter A).card : ℚ) / (Fintype.card α)

#eval prob (fun n : Fin 6 => n.val % 2 = 1)

#eval prob (fun p : Fin 6 × Fin 6 => p.1.val + p.2.val + 2 = 7)

example : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun p => p.1.val + p.2.val + 2 = 7)).card = 6 := by decide

example : prob (fun p : Fin 6 × Fin 6 => p.1.val + p.2.val + 2 = 7) = 1 / 6 := by
  unfold prob
  have h1 : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun p => p.1.val + p.2.val + 2 = 7)).card = 6 := by decide
  rw [h1]
  simp
  norm_num

#eval prob (fun p : Fin 2 × Fin 2 => p.1.val = 1 ∧ p.2.val = 1)

#eval prob (fun p : Fin 2 × Fin 2 => p.1.val = 1) * prob (fun p : Fin 2 × Fin 2 => p.2.val = 1)

def mean (l : List ℚ) : ℚ := l.sum / l.length

#eval mean [0, 0, 0, 0, 100]

#eval ([0, 0, 0, 0, 100] : List ℚ).filter (fun x => x < mean [0, 0, 0, 0, 100]) |>.length

def median5 (l : List ℚ) : ℚ := (l.mergeSort (fun a b => a ≤ b))[2]!

#eval median5 [0, 0, 0, 0, 100]
#eval median5 [3, 1, 4, 1, 5]

#print MeasureTheory.IsProbabilityMeasure

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : ((Finset.range 6).filter (fun n => n % 2 = 0)).card = 3 := by
  sorry
-/
