import Mathlib
-- 『Lean はなぜ証明できるのか』第20章　極限と微分
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

example : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |(1 : ℝ) / (n + 1) - 0| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / ε < n + 1 := by linarith
  rw [div_lt_iff₀ hε] at h1
  linarith

#print Filter.Tendsto

example : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

example : HasDerivAt (fun x : ℝ => x ^ 2) (2 * 3) 3 := by
  simpa using hasDerivAt_pow 2 (3 : ℝ)

#print HasDerivAt

example (x : ℝ) : deriv (fun x : ℝ => x ^ 2) x = 2 * x := by
  simp

example (x : ℝ) : deriv (fun x : ℝ => x ^ 3) x = 3 * x ^ 2 := by
  simp

example : deriv Real.exp 0 = 1 := by simp

example : ∫ x in (0:ℝ)..1, x = 1 / 2 := by
  simp [integral_id]

example : ∫ x in (0:ℝ)..1, x ^ 2 = 1 / 3 := by
  simp [integral_pow]
  norm_num

#check @intervalIntegral.integral_deriv_eq_sub

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (x : ℝ) : deriv Real.exp x = Real.exp x := by
  sorry
-/
