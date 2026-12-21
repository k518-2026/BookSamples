import Mathlib
-- 『Lean はなぜ証明できるのか』第15章　図形
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

def dist2 (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

example : dist2 (0, 0) (3, 0) + dist2 (3, 0) (3, 4) = dist2 (0, 0) (3, 4) := by
  unfold dist2; norm_num

example : dist2 (0, 0) (3, 4) = 25 := by unfold dist2; norm_num

theorem pyth (x y : ℝ) :
    dist2 (0, 0) (x, 0) + dist2 (x, 0) (x, y) = dist2 (0, 0) (x, y) := by
  unfold dist2; simp only; ring

#print axioms pyth

#check @EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two

example : (3 : ℕ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by decide

#eval (List.range 21).flatMap fun a => (List.range 21).flatMap fun b => (List.range 21).filterMap fun c =>
  if 0 < a ∧ a < b ∧ a * a + b * b = c * c then some (a, b, c) else none

#check Real.pi
#check Real.pi_gt_three
#check Real.pi_lt_four

#print Real.pi

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
def circleAreaBad (r : ℝ) : ℝ := Real.pi * r ^ 2
-/

noncomputable def circleArea (r : ℝ) : ℝ := Real.pi * r ^ 2

example : circleArea 2 = 4 * Real.pi := by unfold circleArea; ring

#check @EuclideanGeometry.angle_add_angle_add_angle_eq_pi

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
example (r : ℝ) : circleArea r = Real.pi * r * r := by
  unfold circleArea
  sorry
-/
