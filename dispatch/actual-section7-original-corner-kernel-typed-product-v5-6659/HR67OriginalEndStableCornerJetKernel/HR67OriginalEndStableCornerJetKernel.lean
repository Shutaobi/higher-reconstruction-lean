import HigherReconstruction.HR67OriginalEndRadicalSquareMixedProduct
import HigherReconstruction.PeifferStable

/-! A kernel element of the actual Corner.read has zero surviving
corner in the original radical-square jet. The product of the
literal two mixed blocks is consumed as a separate checked lemma. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical

private theorem ringHom_through_idempotent_read {A B : Type*} [Ring A] [Ring B]
    (j : A →+* B) (e u w : A) (v : B) (he : j e = v) :
    j (u * e * w) = j u * v * j w := by
  rw [map_mul j, map_mul j, he]

private theorem surviving_sandwich_factor {B : Type*} [Ring B]
    (v u w : B) (hv : v * v = v) :
    (1 - v) * (u * v * w) * (1 - v) = ((1 - v) * u * v) * (v * w * (1 - v)) := by
  calc
    _ = (1 - v) * (u * (v * v) * w) * (1 - v) :=
      congrArg (fun y : B => (1 - v) * (u * y * w) * (1 - v)) hv.symm
    _ = _ := by simp only [mul_assoc]

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))

theorem originalEndRadicalSquare_survivingCorner_zero
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    (x : Λ) (hx : (Standard.C R M).read k x = 0) :
    (1 - q₂ (Standard.C R M).e : Q) * q₂ x * (1 - q₂ (Standard.C R M).e : Q) = 0 := by
  let e : Λ := (Standard.C R M).e
  let j : Λ →+* Q := AlgHom.toRingHom q₂
  let v : Q := originalEndRadicalSquareFreeMark k R M
  let p : Q := 1 - v
  let S : Q → Q := fun y => p * y * p
  have hmark : v = j e := originalEndRadicalSquareFreeMark_mk k R M
  have hv : v * v = v := originalEndRadicalSquareFreeMark_idem k R M
  change (1 - j e) * j x * (1 - j e) = 0
  rw [← hmark]
  change S (j x) = 0
  refine ((Standard.C R M).laws k).sums (fun z : Λ => S (j z) = 0) ?_ ?_ ?_ x hx
  · change p * j 0 * p = 0
    rw [map_zero j, mul_zero, zero_mul]
  · intro u w
    let u₁ : Q := j u
    let w₁ : Q := j w
    have hj : j (u * e * w) = u₁ * v * w₁ :=
      ringHom_through_idempotent_read j e u w v hmark.symm
    have hfac : S (u₁ * v * w₁) = 0 :=
      (surviving_sandwich_factor v u₁ w₁ hv).trans
        (originalEndRadicalSquare_mixedProduct_zero D u₁ w₁)
    change S (j (u * e * w)) = 0
    exact (congrArg S hj).trans hfac
  · intro u w hu hw
    change p * j u * p = 0 at hu
    change p * j w * p = 0 at hw
    change p * j (u + w) * p = 0
    rw [map_add j, mul_add, add_mul, hu, hw, zero_add]

#print axioms originalEndRadicalSquare_survivingCorner_zero
end HigherReconstruction.FiniteQuotient.Recognition
