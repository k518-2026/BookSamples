import Mathlib
-- 『Lean で学ぶ数学の証明』第4部　大学2年の数学（第21〜27章）
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Part4


-- ======== 第21章　群の基礎 ========

theorem identity_unique {G : Type} [Group G] (e : G)
    (h : ∀ a : G, e * a = a) : e = 1 := by
  have h1 := h 1
  simpa using h1

theorem inverse_unique {G : Type} [Group G] (a b c : G)
    (h1 : a * b = 1) (h2 : a * c = 1) : b = c := by
  calc b = a⁻¹ * (a * b) := by rw [inv_mul_cancel_left]
    _ = a⁻¹ * (a * c) := by rw [h1, h2]
    _ = c := by rw [inv_mul_cancel_left]

theorem inv_mul_ex {G : Type} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  exact mul_inv_rev a b

theorem order_two_comm {G : Type} [Group G]
    (h : ∀ g : G, g * g = 1) (a b : G) : a * b = b * a := by
  have inv_self : ∀ g : G, g⁻¹ = g :=
    fun g => inv_eq_of_mul_eq_one_right (h g)
  calc a * b = (a * b)⁻¹ := (inv_self (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv_self, inv_self]

def threeZ : AddSubgroup ℤ where
  carrier := {x | 3 ∣ x}
  add_mem' := by
    intro a b ha hb
    exact dvd_add ha hb
  zero_mem' := dvd_zero 3
  neg_mem' := by
    intro x hx
    exact (dvd_neg).mpr hx

theorem six_mem : (6 : ℤ) ∈ threeZ := by
  show 3 ∣ (6 : ℤ)
  norm_num

theorem inf_mem_ex {G : Type} [Group G] (H K : Subgroup G) (x : G)
    (hH : x ∈ H) (hK : x ∈ K) : x ∈ H ⊓ K := by
  exact ⟨hH, hK⟩

theorem hom_one {G H : Type} [Group G] [Group H] (f : G →* H) :
    f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by
    rw [← map_mul, mul_one, mul_one]
  exact mul_left_cancel h

theorem hom_inv {G H : Type} [Group G] [Group H] (f : G →* H)
    (a : G) : f a⁻¹ = (f a)⁻¹ := by
  exact map_inv f a

theorem ker_mul {G H : Type} [Group G] [Group H] (f : G →* H)
    (a b : G) (ha : a ∈ f.ker) (hb : b ∈ f.ker) :
    a * b ∈ f.ker := by
  rw [MonoidHom.mem_ker] at *
  rw [map_mul, ha, hb, mul_one]

theorem lagrange_ex {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) : Nat.card H ∣ Nat.card G := by
  exact Subgroup.card_subgroup_dvd_card H

theorem s3_nonabelian : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a := by
  decide

theorem zpow_comm_ex {G : Type} [Group G] (g : G) (m n : ℤ) :
    g ^ m * g ^ n = g ^ n * g ^ m := by
  rw [← zpow_add, ← zpow_add, add_comm]

theorem order_dvd_card {G : Type} [Group G] [Fintype G] (g : G) :
    orderOf g ∣ Fintype.card G := by
  exact orderOf_dvd_card

theorem conj_ker {G H : Type} [Group G] [Group H] (f : G →* H)
    (g k : G) (hk : k ∈ f.ker) : g * k * g⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker] at *
  rw [map_mul, map_mul, hk, mul_one, map_inv, mul_inv_cancel]

theorem normal_ker {G H : Type} [Group G] [Group H] (f : G →* H) :
    f.ker.Normal := by
  infer_instance

theorem first_iso {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nonempty ((G ⧸ f.ker) ≃* f.range) := by
  exact ⟨QuotientGroup.quotientKerEquivRange f⟩


-- ======== 第22章　環と体 ========

theorem ring_expand {R : Type} [CommRing R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

theorem mul_zero_hand {R : Type} [Ring R] (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  exact add_left_cancel h

theorem neg_one_mul_ex {R : Type} [Ring R] (a : R) : (-1) * a = -a := by
  simp

theorem no_zero_div (a b : ℤ) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  exact mul_eq_zero.mp h

theorem field_inv {K : Type} [Field K] (x : K) (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  exact mul_inv_cancel₀ hx

theorem ex22_inv {K : Type} [Field K] (x y : K) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  exact mul_inv x y

theorem zmod5_mul : (2 : ZMod 5) * 3 = 1 := by
  decide

theorem zmod6_zero_div : (2 : ZMod 6) * 3 = 0 := by
  decide

theorem ideal_mem : (6 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
  rw [Ideal.mem_span_singleton]
  norm_num

theorem poly_eval :
    Polynomial.eval 1 (Polynomial.X ^ 2 - 1 : Polynomial ℝ) = 0 := by
  simp

theorem ring_hom_ex : (Int.castRingHom (ZMod 5)) 7 = 2 := by
  decide

theorem zmod_field_ex : IsField (ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact Field.toIsField (ZMod 5)

theorem zmod5_inv : (3 : ZMod 5)⁻¹ = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact inv_eq_of_mul_eq_one_right (by decide +revert)

theorem matrix_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  decide

theorem factor_theorem (p : Polynomial ℝ) (a : ℝ) :
    (Polynomial.X - Polynomial.C a) ∣ p ↔ p.IsRoot a := by
  exact Polynomial.dvd_iff_isRoot


-- ======== 第23章　線形代数 ========

theorem submodule_comb {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (u v : V) (hu : u ∈ W) (hv : v ∈ W) :
    u + (2 : ℝ) • v ∈ W := by
  exact W.add_mem hu (W.smul_mem 2 hv)

theorem zero_smul_ex {V : Type} [AddCommGroup V] [Module ℝ V]
    (v : V) : (0 : ℝ) • v = 0 := by
  exact zero_smul ℝ v

theorem lin_indep_std :
    LinearIndependent ℝ ![(![1, 0] : Fin 2 → ℝ), ![0, 1]] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

theorem ker_bot {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) :
    LinearMap.ker f = ⊥ := by
  exact LinearMap.ker_eq_bot.mpr hf

theorem rank_nullity {V W : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) :
    Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f)
      = Module.finrank ℝ V := by
  exact LinearMap.finrank_range_add_finrank_ker f

theorem det2 (a b c d : ℝ) :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  exact Matrix.det_fin_two_of a b c d

theorem det_mul_ex (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).det = A.det * B.det := by
  exact Matrix.det_mul A B

theorem finrank_ex : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
  simp

theorem span_ex : Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ), ![0, 1]} = ⊤ := by
  ext v
  simp only [Submodule.mem_top, iff_true]
  have h : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem eigen_ex :
    (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]
      = (2 : ℝ) • ![1, 0] := by
  ext i
  fin_cases i <;> simp

theorem det_inv_ex (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det ≠ 0) :
    A * A⁻¹ = 1 := by
  exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)


-- ======== 第24章　位相の入門 ========

theorem open_interval (a b : ℝ) : IsOpen (Set.Ioo a b) := by
  exact isOpen_Ioo

theorem open_union {X : Type} [TopologicalSpace X] (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∪ t) := by
  exact hs.union ht

theorem open_inter {X : Type} [TopologicalSpace X] (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t) := by
  exact hs.inter ht

theorem cont_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (s : Set Y) (hs : IsOpen s) :
    IsOpen (f ⁻¹' s) := by
  exact hf.isOpen_preimage s hs

theorem comp_cont {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) (g : Y → Z)
    (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) := by
  rw [continuous_def]
  intro s hs
  exact hf.isOpen_preimage _ (hg.isOpen_preimage s hs)

theorem ex24_open : IsOpen {x : ℝ | x > 2} := by
  exact isOpen_lt continuous_const continuous_id

theorem closed_interval (a b : ℝ) : IsClosed (Set.Icc a b) := by
  exact isClosed_Icc

theorem compact_interval (a b : ℝ) : IsCompact (Set.Icc a b) := by
  exact isCompact_Icc

theorem max_exists (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  exact isCompact_Icc.exists_isMaxOn hne hf.continuousOn

theorem ex24_closed (f : ℝ → ℝ) (hf : Continuous f) :
    IsClosed (f ⁻¹' {0}) := by
  exact isClosed_singleton.preimage hf

theorem tri_ineq {X : Type} [MetricSpace X] (x y z : X) :
    dist x z ≤ dist x y + dist y z := by
  exact dist_triangle x y z

theorem closure_ex : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 := by
  exact closure_Ioo (by norm_num)

theorem connected_interval (a b : ℝ) : IsPreconnected (Set.Icc a b) := by
  exact isPreconnected_Icc

theorem open_empty_univ {X : Type} [TopologicalSpace X] :
    IsOpen (∅ : Set X) ∧ IsOpen (Set.univ : Set X) := by
  exact ⟨isOpen_empty, isOpen_univ⟩

theorem interior_subset_ex {X : Type} [TopologicalSpace X] (s : Set X) :
    interior s ⊆ s := by
  exact interior_subset

theorem closure_min {X : Type} [TopologicalSpace X] (s t : Set X)
    (h : s ⊆ t) (ht : IsClosed t) : closure s ⊆ t := by
  exact closure_minimal h ht

theorem unique_limit {X : Type} [TopologicalSpace X] [T2Space X]
    (a : ℕ → X) (x y : X)
    (hx : Filter.Tendsto a Filter.atTop (nhds x))
    (hy : Filter.Tendsto a Filter.atTop (nhds y)) : x = y := by
  exact tendsto_nhds_unique hx hy

theorem compact_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (s : Set X) (hs : IsCompact s) :
    IsCompact (f '' s) := by
  exact hs.image hf

theorem connected_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (s : Set X) (hs : IsPreconnected s) :
    IsPreconnected (f '' s) := by
  exact hs.image f hf.continuousOn


-- ======== 第25章　圏論の入門：圏と関手 ========

open CategoryTheory

universe v u

theorem id_comp_ex {C : Type u} [Category.{v} C] {X Y : C}
    (f : X ⟶ Y) : 𝟙 X ≫ f = f := by
  exact Category.id_comp f

theorem comp_id_ex {C : Type u} [Category.{v} C] {X Y : C}
    (f : X ⟶ Y) : f ≫ 𝟙 Y = f := by
  exact Category.comp_id f

theorem assoc_ex {C : Type u} [Category.{v} C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := by
  exact Category.assoc f g h

example (α β γ : Type) (f : α ⟶ β) (g : β ⟶ γ) : α ⟶ γ := f ≫ g

theorem types_comp (α β γ : Type) (f : α ⟶ β) (g : β ⟶ γ) (x : α) :
    (f ≫ g) x = g (f x) := by
  rfl

example : (2 : ℕ) ⟶ 5 := homOfLE (by norm_num)

theorem preorder_comp (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    homOfLE h1 ≫ homOfLE h2 = homOfLE (h1.trans h2) := by
  rfl

theorem id_unique {C : Type u} [Category.{v} C] {X : C} (e : X ⟶ X)
    (h : ∀ (Y : C) (f : Y ⟶ X), f ≫ e = f) : e = 𝟙 X := by
  have h1 := h X (𝟙 X)
  simpa using h1

theorem iso_hom_inv {C : Type u} [Category.{v} C] {X Y : C}
    (f : X ≅ Y) : f.hom ≫ f.inv = 𝟙 X := by
  exact f.hom_inv_id

theorem iso_inv_unique {C : Type u} [Category.{v} C] {X Y : C}
    (f : X ⟶ Y) (g g' : Y ⟶ X)
    (h1 : f ≫ g = 𝟙 X) (h2 : g' ≫ f = 𝟙 Y) : g = g' := by
  calc g = 𝟙 Y ≫ g := by rw [Category.id_comp]
    _ = (g' ≫ f) ≫ g := by rw [h2]
    _ = g' ≫ (f ≫ g) := by rw [Category.assoc]
    _ = g' := by rw [h1, Category.comp_id]

theorem functor_comp {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] (F : C ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g := by
  exact F.map_comp f g

theorem functor_id {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] (F : C ⥤ D) (X : C) :
    F.map (𝟙 X) = 𝟙 (F.obj X) := by
  exact F.map_id X

def functor_iso {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] (F : C ⥤ D) {X Y : C} (e : X ≅ Y) :
    F.obj X ≅ F.obj Y :=
  F.mapIso e

example (f : ℕ → ℕ) (hf : Monotone f) : ℕ ⥤ ℕ := hf.functor


-- ======== 第26章　圏論の入門：自然変換・普遍性・米田の補題 ========

theorem naturality_ex {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ α.app Y = α.app X ≫ G.map f := by
  exact α.naturality f

theorem nat_vcomp_app {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X := by
  exact NatTrans.vcomp_app α β X

theorem prod_lift_fst (α β γ : Type) (f : γ ⟶ α) (g : γ ⟶ β) :
    Limits.prod.lift f g ≫ Limits.prod.fst = f := by
  exact Limits.prod.lift_fst f g

theorem prod_uniq (α β γ : Type) (f : γ ⟶ α) (g : γ ⟶ β)
    (h : γ ⟶ α ⨯ β)
    (h1 : h ≫ Limits.prod.fst = f) (h2 : h ≫ Limits.prod.snd = g) :
    h = Limits.prod.lift f g := by
  apply Limits.prod.hom_ext
  · simp [h1]
  · simp [h2]

example {C : Type u} [Category.{u} C] (X : C) (F : Cᵒᵖ ⥤ Type u) :
    (yoneda.obj X ⟶ F) ≃ F.obj (Opposite.op X) := yonedaEquiv

example {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) := adj.homEquiv X Y

example (α β γ : Type) : (α × β → γ) ≃ (α → β → γ) :=
  Equiv.curry α β γ

theorem curry_apply (α β γ : Type) (f : α × β → γ) (a : α) (b : β) :
    Equiv.curry α β γ f a b = f (a, b) := by
  rfl

theorem floor_adj (n : ℤ) (x : ℝ) : (n : ℝ) ≤ x ↔ n ≤ Int.floor x := by
  exact Int.le_floor.symm

example : GaloisConnection (Int.cast : ℤ → ℝ) Int.floor := Int.gc_coe_floor


-- ======== 第27章　自分で定理を書く・Mathlib の探し方 ========

example (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by
  exact?

#check mul_comm

#check @Nat.dvd_antisymm

theorem my_theorem (a b : ℝ) (h : 0 < a) (hb : 0 < b) :
    0 < a * b := by
  positivity

#print axioms my_theorem


-- ======== 第27章　27_ex4 ========

end Part4
