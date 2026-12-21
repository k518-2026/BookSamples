import Mathlib
-- 『Lean で学ぶ数学の証明』第1部　中学校までの数学（第1〜7章）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Part1


-- ======== 第1章　Lean とは何か、どう動かすか ========

#eval 2 + 3

#check ℝ
#check (2 : ℝ) + 3

example : (2 : ℝ) + 3 = 5 := by
  norm_num

theorem two_add_three : (2 : ℕ) + 3 = 5 := by
  norm_num

theorem unfinished (x : ℝ) : x + 0 = x := by
  sorry


-- ======== 第2章　文字式と等式 ========

theorem expand_sq (a b : ℝ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

theorem expand_sq_sub (a b : ℝ) :
    (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
  ring

theorem diff_sq (a b : ℝ) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

theorem expand_xa_xb (x a b : ℝ) :
    (x + a) * (x + b) = x ^ 2 + (a + b) * x + a * b := by
  ring

theorem factor_quad (x : ℝ) :
    x ^ 2 - 5 * x + 6 = (x - 2) * (x - 3) := by
  ring

theorem root_three (x : ℝ) (h : x = 3) :
    x ^ 2 - 5 * x + 6 = 0 := by
  rw [h]
  norm_num

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
theorem fail_example (x : ℝ) (h : x = 3) :
    x ^ 2 - 5 * x + 6 = 0 := by
  rw [h]
-/

theorem calc_example (a b : ℝ) :
    (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by
  calc (a + b) ^ 2 - (a - b) ^ 2
      = (a ^ 2 + 2 * a * b + b ^ 2) - (a ^ 2 - 2 * a * b + b ^ 2) := by ring
    _ = 4 * a * b := by ring


-- ======== 第3章　方程式を解く ========

theorem solve_linear (x : ℝ) (h : 2 * x + 3 = 11) : x = 4 := by
  linarith

theorem solve_frac (x : ℝ) (h : x / 2 + 1 = 4) : x = 6 := by
  linarith

theorem simul (x y : ℝ) (h1 : x + y = 5) (h2 : x - y = 1) :
    x = 3 ∧ y = 2 := by
  constructor
  · linarith
  · linarith

theorem solve_quad (x : ℝ) (h : x ^ 2 - 5 * x + 6 = 0) :
    x = 2 ∨ x = 3 := by
  have h2 : (x - 2) * (x - 3) = 0 := by
    calc (x - 2) * (x - 3) = x ^ 2 - 5 * x + 6 := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    linarith
  · right
    linarith

theorem line_through (f : ℝ → ℝ) (hf : ∀ t, f t = 2 * t + 1) :
    f 1 = 3 := by
  rw [hf]
  norm_num


-- ======== 第4章　文字式で説明する ========

theorem even_add_even_mid (m n : ℤ)
    (hm : ∃ a, m = 2 * a) (hn : ∃ b, n = 2 * b) :
    ∃ c, m + n = 2 * c := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a + b, by rw [ha, hb]; ring⟩

theorem odd_add_odd_mid (m n : ℤ)
    (hm : ∃ a, m = 2 * a + 1) (hn : ∃ b, n = 2 * b + 1) :
    ∃ c, m + n = 2 * c := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a + b + 1, by rw [ha, hb]; ring⟩

theorem three_consecutive (n : ℤ) :
    ∃ c, n + (n + 1) + (n + 2) = 3 * c := by
  exact ⟨n + 1, by ring⟩

theorem consecutive_two_odd (n : ℤ) :
    ∃ c, n + (n + 1) = 2 * c + 1 := by
  exact ⟨n, by ring⟩

theorem two_digit_nine (a b : ℤ) :
    ∃ c, (10 * a + b) - (a + b) = 9 * c := by
  exact ⟨a, by ring⟩

theorem odd_mul_odd_mid (m n : ℤ)
    (hm : ∃ a, m = 2 * a + 1) (hn : ∃ b, n = 2 * b + 1) :
    ∃ c, m * n = 2 * c + 1 := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨2 * a * b + a + b, by rw [ha, hb]; ring⟩


-- ======== 第5章　不等式の性質 ========

theorem ineq_add (a b c : ℝ) (h : a < b) : a + c < b + c := by
  linarith

theorem ineq_mul_pos (a b c : ℝ) (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  exact mul_lt_mul_of_pos_right h hc

theorem ineq_mul_neg (a b c : ℝ) (h : a < b) (hc : c < 0) :
    b * c < a * c := by
  nlinarith

theorem sq_nonneg_ex (a : ℝ) : 0 ≤ a ^ 2 := by
  exact sq_nonneg a

theorem sq_sum_ge (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem solve_ineq (x : ℝ) (h : 3 * x - 2 > 7) : x > 3 := by
  linarith


-- ======== 第6章　「ならば」「逆」「対偶」「反例」 ========

theorem forward_true : ∀ x : ℝ, x > 2 → x ^ 2 > 4 := by
  intro x hx
  nlinarith

theorem converse_false :
    ¬ (∀ x : ℝ, x ^ 2 > 4 → x > 2) := by
  intro h
  have h2 : (-3 : ℝ) > 2 := h (-3) (by norm_num)
  norm_num at h2

theorem contra_example (x : ℝ) : x ^ 2 ≤ 4 → x ≤ 2 := by
  intro h
  by_contra hx
  have hx2 : 2 < x := not_le.mp hx
  nlinarith

theorem and_example (x : ℝ) (h : 1 < x ∧ x < 3) :
    0 < x ∧ x < 4 := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · linarith
  · linarith

theorem or_example (x : ℝ) (h : x < 0 ∨ x > 10) : x ≠ 5 := by
  rcases h with h | h
  · intro h5
    linarith
  · intro h5
    linarith


-- ======== 第7章　角度と面積の計算 ========

theorem triangle_angle (a b c : ℝ)
    (h : a + b + c = 180) (ha : a = 50) (hb : b = 60) :
    c = 70 := by
  linarith

theorem isosceles_base (a b c : ℝ)
    (h : a + b + c = 180) (hab : a = b) (hc : c = 40) :
    a = 70 := by
  linarith

theorem exterior_angle (a b c d : ℝ)
    (h1 : a + b + c = 180) (h2 : c + d = 180) :
    d = a + b := by
  linarith

theorem triangle_area (b h S : ℝ)
    (hS : S = b * h / 2) (hb : b = 6) (hh : h = 4) :
    S = 12 := by
  rw [hS, hb, hh]
  norm_num

theorem pythagoras_by_area (a b c : ℝ)
    (h : (a + b) ^ 2 = 4 * (a * b / 2) + c ^ 2) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  nlinarith [h]

theorem three_four_five : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  norm_num


-- ======== 第7章　07_ex1 ========

end Part1
