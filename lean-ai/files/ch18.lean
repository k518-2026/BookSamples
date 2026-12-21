import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』第18章　群論を AI に書かせる
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Ch18

variable {G : Type*} [Group G]

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (a b : G) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := mul_inv a b
-/

#check @mul_inv
#check @mul_inv_rev

example (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b

example {H : Type*} [CommGroup H] (a b : H) : (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  mul_inv a b

example : ∃ (a b : Equiv.Perm (Fin 3)), (a * b)⁻¹ ≠ a⁻¹ * b⁻¹ := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide

example (a b c : G) (h : a * b = a * c) : b = c := by
  calc b = a⁻¹ * (a * b) := by group
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = c := by group

end Ch18
