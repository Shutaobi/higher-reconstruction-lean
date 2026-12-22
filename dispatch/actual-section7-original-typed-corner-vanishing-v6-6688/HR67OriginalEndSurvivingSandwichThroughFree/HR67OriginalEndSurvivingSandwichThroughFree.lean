import HigherReconstruction.HR67OriginalEndSurvivingSandwichAddHom
import HigherReconstruction.HR67OriginalEndRadicalSquareMixedProduct

/-! The typed actual surviving sandwich vanishes on one original
End product through the deleted idempotent. All rebracketing is
proved on independent ring carriers before specialising to the jet. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical

private theorem ringHom_sandwichAddHom_through_idempotent {A B : Type*} [Ring A] [Ring B]
    (j : A →+* B) (e u w : A) (v : B) (he : j e = v) (hv : v * v = v) :
    ringHom_sandwichAddHom j (1 - v) (u * e * w) =
      ((1 - v) * j u * v) * (v * j w * (1 - v)) := by
  have hm : j (u * e * w) = j u * v * j w := by rw [map_mul j, map_mul j, he]
  calc
    _ = (1 - v) * j (u * e * w) * (1 - v) := rfl
    _ = (1 - v) * (j u * v * j w) * (1 - v) :=
      congrArg (fun z : B => (1 - v) * z * (1 - v)) hm
    _ = (1 - v) * (j u * (v * v) * j w) * (1 - v) :=
      congrArg (fun z : B => (1 - v) * (j u * z * j w) * (1 - v)) hv.symm
    _ = _ := by simp only [mul_assoc]

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))

theorem originalEndSurvivingSandwichAddHom_throughFree_zero
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) (u w : Λ) :
    originalEndSurvivingSandwichAddHom k R M (u * (Standard.C R M).e * w) = 0 := by
  let j : Λ →+* Q := AlgHom.toRingHom q₂
  let e : Λ := (Standard.C R M).e
  let v : Q := originalEndRadicalSquareFreeMark k R M
  have he : j e = v := (originalEndRadicalSquareFreeMark_mk k R M).symm
  have hv : v * v = v := originalEndRadicalSquareFreeMark_idem k R M
  have hz := originalEndRadicalSquare_mixedProduct_zero D (j u) (j w)
  change ringHom_sandwichAddHom j (1 - v) (u * e * w) = 0
  exact (ringHom_sandwichAddHom_through_idempotent j e u w v he hv).trans hz

#print axioms originalEndSurvivingSandwichAddHom_throughFree_zero
end HigherReconstruction.FiniteQuotient.Recognition
