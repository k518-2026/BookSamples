import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第5章　命題のすり替えを見つける
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch05

theorem sq_eq_imp_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

example : ¬ ∀ a b : ℝ, a ^ 2 = b ^ 2 → a = b := by
  intro h
  have h1 := h 1 (-1) (by norm_num)
  norm_num at h1

example (x : ℝ) (h1 : 1 < x) (h2 : x < 1) : x = 100 := by
  linarith

theorem prime_property (p : ℕ) (hp : p.Prime) (h4 : 4 ∣ p) :
    p ^ 2 + 1 = 17 := by
  have h2 : 2 ∣ p := dvd_trans (by norm_num) h4
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
  · norm_num at h
  · subst h; norm_num at h4

example (p : ℕ) (hp : p.Prime) (h4 : 4 ∣ p) : False := by
  have h2 : 2 ∣ p := dvd_trans (by norm_num) h4
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
  · norm_num at h
  · subst h; norm_num at h4

theorem am_gm_like (x : ℝ) (hx : 0 < x) : x + 1 / x > 0 := by
  positivity

theorem am_gm_two (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  have key : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have : (x - 1) ^ 2 / x ≥ 0 := by positivity
  linarith

-- 相加平均と相乗平均の関係：x > 0 のとき x + 1/x ≥ 2
theorem am_gm_inequality (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 1 := by
  have := am_gm_two x hx
  linarith

end Ch05
