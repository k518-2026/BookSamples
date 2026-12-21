import Mathlib
-- 『Lean で学ぶ数学の証明』第2部　高等学校の数学（第8〜15章）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Part2


-- ======== 第8章　整式と不等式の証明 ========

theorem cube_expand (a b : ℝ) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  ring

theorem cube_sum_factor (a b : ℝ) :
    a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  ring

theorem binom_4 (x y : ℝ) :
    (x + y) ^ 4 = x ^ 4 + 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2
      + 4 * x * y ^ 3 + y ^ 4 := by
  ring

theorem identity_coeff (a b c d : ℝ)
    (h : ∀ x : ℝ, a * x + b = c * x + d) : a = c ∧ b = d := by
  have h0 := h 0
  have h1 := h 1
  constructor
  · linarith
  · linarith

theorem three_var (a b c : ℝ) :
    a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sq_sum_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem a3b3 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem am_gm_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (a - b)]

theorem am_gm_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have h2 : 0 ≤ (x - 1) ^ 2 / x := by positivity
  linarith

theorem abs_tri (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  exact abs_add_le a b

theorem abs_sub_abs_ex (a b : ℝ) : |a| - |b| ≤ |a - b| := by
  exact abs_sub_abs_le_abs_sub a b

theorem cauchy2 (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]


-- ======== 第9章　二次関数と二次方程式 ========

theorem complete_square (x : ℝ) :
    x ^ 2 + 2 * x + 3 = (x + 1) ^ 2 + 2 := by
  ring

theorem min_value (x : ℝ) : 2 ≤ x ^ 2 + 2 * x + 3 := by
  nlinarith [sq_nonneg (x + 1)]

example : (-1 : ℝ) ^ 2 + 2 * (-1) + 3 = 2 := by
  norm_num

theorem vertex_ex (x : ℝ) : 3 ≤ x ^ 2 - 4 * x + 7 := by
  nlinarith [sq_nonneg (x - 2)]

theorem min_all (x : ℝ) : -1 ≤ x ^ 2 - 2 * x := by
  nlinarith [sq_nonneg (x - 1)]

theorem max_on_interval (x : ℝ) (h0 : 0 ≤ x) (h3 : x ≤ 3) :
    x ^ 2 - 2 * x ≤ 3 := by
  nlinarith

theorem no_real_root (x : ℝ) : x ^ 2 + x + 1 ≠ 0 := by
  nlinarith [sq_nonneg (x + 1 / 2)]

theorem quad_formula (a b c x : ℝ) (ha : a ≠ 0)
    (hD : 0 ≤ b ^ 2 - 4 * a * c)
    (hx : a * x ^ 2 + b * x + c = 0) :
    x = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
    x = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hs : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c :=
    Real.sq_sqrt hD
  have h1 : (2 * a * x + b) ^ 2
      = Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 := by
    have e : (2 * a * x + b) ^ 2
        = 4 * a * (a * x ^ 2 + b * x + c) + (b ^ 2 - 4 * a * c) := by ring
    rw [hs, e, hx]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
  · left
    field_simp
    linarith
  · right
    field_simp
    linarith

theorem vieta (p q a b : ℝ)
    (h : ∀ x : ℝ, x ^ 2 + p * x + q = (x - a) * (x - b)) :
    a + b = -p ∧ a * b = q := by
  have h0 := h 0
  have h1 := h 1
  constructor <;> nlinarith [h0, h1]

theorem ineq_between (x : ℝ) (h : x ^ 2 - 3 * x + 2 < 0) :
    1 < x ∧ x < 2 := by
  constructor
  · by_contra hx
    have hx' : x ≤ 1 := not_lt.mp hx
    nlinarith
  · by_contra hx
    have hx' : 2 ≤ x := not_lt.mp hx
    nlinarith


-- ======== 第10章　論理と集合 ========

theorem bool_comm : ∀ p q : Bool, (p && q) = (q && p) := by
  decide

theorem imp_iff_or (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  exact imp_iff_not_or

theorem sq_eq_four_iff (x : ℝ) : x ^ 2 = 4 ↔ x = 2 ∨ x = -2 := by
  constructor
  · intro h
    have h2 : (x - 2) * (x + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem subset_def_ex {α : Type} (A B : Set α) :
    A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B := by
  exact Iff.rfl

theorem inter_sub (A B : Set ℕ) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.1

theorem sub_union (A B : Set ℕ) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx

theorem de_morgan (A B : Set ℕ) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  simp

theorem exists_sqrt_two : ∃ x : ℝ, x ^ 2 = 2 := by
  exact ⟨Real.sqrt 2, Real.sq_sqrt (by norm_num)⟩

theorem neg_forall (P : ℕ → Prop) (h : ¬ ∀ n, P n) :
    ∃ n, ¬ P n := by
  exact not_forall.mp h

theorem neg_exists (P : ℕ → Prop) (h : ¬ ∃ n, P n) :
    ∀ n, ¬ P n := by
  exact not_exists.mp h

theorem not_forall_ex : ¬ (∀ n : ℕ, n < 5) := by
  intro h
  have := h 5
  omega

theorem forall_exists_ex : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  exact ⟨x + 1, by linarith⟩

theorem exists_forall_false : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  obtain ⟨y, hy⟩ := h
  have := hy y
  linarith


-- ======== 第11章　背理法・対偶・場合分け ========

theorem no_max_int : ¬ ∃ M : ℤ, ∀ n : ℤ, n ≤ M := by
  rintro ⟨M, h⟩
  have := h (M + 1)
  omega

theorem sq_even_imp_even (n : ℤ) (h : Even (n ^ 2)) : Even n := by
  exact (Int.even_pow' (by norm_num)).mp h

theorem sq_even_imp_even' (n : ℤ) (h : Even (n ^ 2)) : Even n := by
  by_contra hn
  rw [Int.not_even_iff_odd] at hn
  have h2 : Odd (n ^ 2) := hn.pow
  rw [← Int.not_even_iff_odd] at h2
  exact h2 h

theorem sqrt2_core (p q : ℤ) (h : p ^ 2 = 2 * q ^ 2) :
    2 ∣ p ∧ 2 ∣ q := by
  have hp2 : Even (p ^ 2) := ⟨q ^ 2, by rw [h]; ring⟩
  have hp : Even p := (Int.even_pow' (by norm_num)).mp hp2
  obtain ⟨k, hk⟩ := hp
  have hq2 : q ^ 2 = 2 * k ^ 2 := by
    rw [hk] at h
    nlinarith
  have hq2' : Even (q ^ 2) := ⟨k ^ 2, by rw [hq2]; ring⟩
  have hq : Even q := (Int.even_pow' (by norm_num)).mp hq2'
  exact ⟨even_iff_two_dvd.mp ⟨k, hk⟩, even_iff_two_dvd.mp hq⟩

theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  exact irrational_sqrt_two

theorem infinitely_many_primes (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
  have h1 : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  let p := Nat.minFac (n.factorial + 1)
  have hp : p.Prime := Nat.minFac_prime h1
  refine ⟨p, ?_, hp⟩
  by_contra hlt
  have hle : p ≤ n := by omega
  have hd1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle
  have hd2 : p ∣ n.factorial + 1 := Nat.minFac_dvd _
  have hd3 : p ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd3)

theorem square_mod_four (n : ℤ) :
    ∃ c, n ^ 2 = 4 * c ∨ n ^ 2 = 4 * c + 1 := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · exact ⟨k ^ 2, Or.inl (by rw [hk]; ring)⟩
  · exact ⟨k ^ 2 + k, Or.inr (by rw [hk]; ring)⟩

theorem abs_cases_ex (x : ℝ) : x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    linarith


-- ======== 第12章　整数の性質 ========

theorem dvd_trans_ex (a b c : ℤ) (h1 : a ∣ b) (h2 : b ∣ c) :
    a ∣ c := by
  exact dvd_trans h1 h2

theorem dvd_trans_hand (a b c : ℤ) (h1 : a ∣ b) (h2 : b ∣ c) :
    a ∣ c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by rw [hl, hk]; ring⟩

theorem dvd_add_ex (a b c : ℤ) (h1 : a ∣ b) (h2 : a ∣ c) :
    a ∣ b + c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [hk, hl]; ring⟩

theorem gcd_ex : Nat.gcd 12 18 = 6 := by
  norm_num

theorem coprime_ex : Nat.Coprime 8 15 := by
  norm_num

theorem gcd_dvd_ex (a b : ℕ) : Nat.gcd a b ∣ a := by
  exact Nat.gcd_dvd_left a b

theorem prime_97 : Nat.Prime 97 := by
  norm_num

theorem not_prime_91 : ¬ Nat.Prime 91 := by
  norm_num

theorem factors12 : Nat.primeFactorsList 12 = [2, 2, 3] := by
  norm_num

theorem bezout_ex : ∃ x y : ℤ, 3 * x + 5 * y = 1 := by
  exact ⟨2, -1, by norm_num⟩

theorem n3_minus_n (n : ℤ) : 6 ∣ n ^ 3 - n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨
      n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
    omega
  have key : (n ^ 3 - n) % 6 = ((n % 6) ^ 3 - n % 6) % 6 := by
    simp [pow_succ, Int.sub_emod, Int.mul_emod]
  rw [Int.dvd_iff_emod_eq_zero, key]
  rcases h with h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem consecutive_even (n : ℤ) : 2 ∣ n * (n + 1) := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩

theorem modeq_pow (a b : ℤ) (h : a ≡ b [ZMOD 5]) :
    a ^ 2 ≡ b ^ 2 [ZMOD 5] := by
  exact h.pow 2

theorem mod_add_ex (a b n : ℤ) :
    (a + b) % n = ((a % n) + (b % n)) % n := by
  exact Int.add_emod a b n

theorem fermat7 : ∀ a : ZMod 7, a ≠ 0 → a ^ 6 = 1 := by
  decide


-- ======== 第13章　数列と数学的帰納法 ========

theorem sum_id (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_sq (n : ℕ) :
    6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_odd (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem arith_sum (a d : ℝ) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (a + i * d) = n * (2 * a + (n - 1) * d) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_sum_mine (x : ℝ) (n : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem seven_dvd (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨8 * c + 1, by rw [pow_succ]; linarith⟩

theorem recur_closed (a : ℕ → ℝ) (h0 : a 0 = 0)
    (hs : ∀ n, a (n + 1) = 2 * a n + 1) :
    ∀ n, a n = 2 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, pow_succ]
    ring

theorem arith_seq (a : ℕ → ℝ) (d : ℝ)
    (hs : ∀ n, a (n + 1) = a n + d) :
    ∀ n, a n = a 0 + n * d := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [hs, ih]
    push_cast
    ring

theorem fib_ten : Nat.fib 10 = 55 := by
  decide


-- ======== 第14章　指数・対数・三角関数 ========

theorem exp_law (a : ℝ) (m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := by
  exact pow_add a m n

theorem exp_add_ex (x y : ℝ) :
    Real.exp (x + y) = Real.exp x * Real.exp y := by
  exact Real.exp_add x y

theorem exp_log_ex (x : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x) = x := by
  exact Real.exp_log hx

theorem log_exp_ex (x : ℝ) : Real.log (Real.exp x) = x := by
  exact Real.log_exp x

theorem log_mul_ex (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (x * y) = Real.log x + Real.log y := by
  exact Real.log_mul hx hy

theorem log_eight : Real.log 8 = 3 * Real.log 2 := by
  have h : (8 : ℝ) = 2 ^ 3 := by norm_num
  rw [h, Real.log_pow]
  norm_num

theorem logb_ex : Real.logb 2 8 = 3 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]
  simp

theorem sin_cos_sq (x : ℝ) :
    Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x

theorem sin_pi6 : Real.sin (Real.pi / 6) = 1 / 2 := by
  exact Real.sin_pi_div_six

theorem cos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := by
  exact Real.cos_pi_div_three

theorem sin_add_ex (x y : ℝ) :
    Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  exact Real.sin_add x y

theorem cos_double_hand (x : ℝ) :
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  have h1 : Real.cos (2 * x) = Real.cos (x + x) := by ring_nf
  have h2 := Real.sin_sq_add_cos_sq x
  rw [h1, Real.cos_add]
  nlinarith [h2]

theorem cos_double (x : ℝ) :
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  exact Real.cos_two_mul x


-- ======== 第15章　場合の数 ========

theorem card_prod_ex : Fintype.card (Fin 3 × Fin 4) = 12 := by
  simp

theorem fact_5 : Nat.factorial 5 = 120 := by
  decide

theorem desc_fact : Nat.descFactorial 5 2 = 20 := by
  decide

theorem perm_card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  simp [Fintype.card_perm, Nat.factorial]

theorem choose_5_2 : Nat.choose 5 2 = 10 := by
  decide

theorem choose_symm_ex (n k : ℕ) (h : k ≤ n) :
    Nat.choose n k = Nat.choose n (n - k) := by
  exact (Nat.choose_symm h).symm

theorem pascal (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) := by
  exact Nat.choose_succ_succ n k

theorem binom_3 (x y : ℝ) :
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by
  ring

theorem sum_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := by
  exact Nat.sum_range_choose n

theorem subsets_card (n : ℕ) :
    (Finset.powerset (Finset.range n)).card = 2 ^ n := by
  simp

theorem dice_total : Fintype.card (Fin 6 × Fin 6) = 36 := by
  simp

theorem dice_seven :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun p => p.1.val + p.2.val + 2 = 7)).card = 6 := by
  decide


-- ======== 第15章　15_ex2 ========

end Part2
