import HigherReconstruction.HR67RingHomSandwichAddHom
import HigherReconstruction.HR67OriginalEndRadicalSquareFreeMark

/-! The actual additive map from the original End to the
surviving corner in its literal radical-square jet. The typed
zero and sum reads are inherited from the abstract sandwich. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))
local notation "p₀" => (1 - originalEndRadicalSquareFreeMark k R M)

def originalEndSurvivingSandwichAddHom : Λ →+ Q :=
  ringHom_sandwichAddHom (AlgHom.toRingHom q₂) p₀

theorem originalEndSurvivingSandwichAddHom_apply (x : Λ) :
    originalEndSurvivingSandwichAddHom k R M x =
      (1 - q₂ (Standard.C R M).e : Q) * q₂ x * (1 - q₂ (Standard.C R M).e : Q) := rfl

theorem originalEndSurvivingSandwichAddHom_zero :
    originalEndSurvivingSandwichAddHom k R M 0 = 0 :=
  (originalEndSurvivingSandwichAddHom k R M).map_zero

theorem originalEndSurvivingSandwichAddHom_add_eq_zero (u w : Λ)
    (hu : originalEndSurvivingSandwichAddHom k R M u = 0)
    (hw : originalEndSurvivingSandwichAddHom k R M w = 0) :
    originalEndSurvivingSandwichAddHom k R M (u + w) = 0 :=
  ringHom_sandwichAddHom_add_eq_zero (AlgHom.toRingHom q₂) p₀ u w hu hw

#print axioms originalEndSurvivingSandwichAddHom_apply
#print axioms originalEndSurvivingSandwichAddHom_zero
#print axioms originalEndSurvivingSandwichAddHom_add_eq_zero
end HigherReconstruction.FiniteQuotient.Recognition
