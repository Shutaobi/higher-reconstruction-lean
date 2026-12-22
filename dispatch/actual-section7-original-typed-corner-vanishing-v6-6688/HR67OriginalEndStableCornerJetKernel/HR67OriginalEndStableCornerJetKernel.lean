import HigherReconstruction.HR67OriginalEndSurvivingSandwichThroughFree
import HigherReconstruction.PeifferStable

/-! The original stable quotient kernel has zero surviving corner
in the original radical-square jet. Consume only the typed
zero, generator and addition reads of the same additive map. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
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
  let m : Λ →+ Q := originalEndSurvivingSandwichAddHom k R M
  have hm : m x = 0 :=
    ((Standard.C R M).laws k).sums (fun z : Λ => m z = 0)
      (originalEndSurvivingSandwichAddHom_zero k R M)
      (fun u w => originalEndSurvivingSandwichAddHom_throughFree_zero D u w)
      (fun u w hu hw => originalEndSurvivingSandwichAddHom_add_eq_zero k R M u w hu hw) x hx
  exact (originalEndSurvivingSandwichAddHom_apply k R M x).symm.trans hm

#print axioms originalEndRadicalSquare_survivingCorner_zero
end HigherReconstruction.FiniteQuotient.Recognition
