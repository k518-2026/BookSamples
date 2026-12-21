import Mathlib
-- 『Lean はなぜ証明できるのか』第14章　関数とグラフ
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def f (x : ℝ) : ℝ := 2 * x + 1

#check f

example : f 3 = 7 := by unfold f; norm_num

#check (fun x : ℝ => x ^ 2)

example : (fun x : ℕ => x + x) = (fun x => 2 * x) := by
  funext x
  omega

#check @funext

#print axioms funext

def graphF : Set (ℝ × ℝ) := {p | p.2 = p.1 ^ 2}  -- y = x² のグラフ（上の f のグラフではありません）

example : ((2 : ℝ), (4 : ℝ)) ∈ graphF := by
  simp [graphF]; norm_num

example : ((2 : ℝ), (5 : ℝ)) ∉ graphF := by
  simp [graphF]; norm_num

#print StrictMono

example : StrictMono f := by
  intro a b h
  unfold f
  linarith

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example : StrictMono (fun x : ℝ => x ^ 2) := by
  intro a b h
  show a ^ 2 < b ^ 2
  nlinarith
-/

example : ¬ StrictMono (fun x : ℝ => x ^ 2) := by
  intro h
  have := h (show (-2 : ℝ) < -1 by norm_num)
  norm_num at this

example : StrictMonoOn (fun x : ℝ => x ^ 2) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  show a ^ 2 < b ^ 2
  nlinarith

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example : StrictMono (fun x : ℝ => -x) := by
  intro a b h
  show -a < -b
  linarith
-/

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example : Function.Injective f := by
  intro a b h
  unfold f at h
  sorry
-/
