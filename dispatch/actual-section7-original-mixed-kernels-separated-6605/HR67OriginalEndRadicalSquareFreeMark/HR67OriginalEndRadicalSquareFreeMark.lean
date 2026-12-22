import HigherReconstruction.HR67OriginalEndFirstArrowLayer
import HigherReconstruction.PeifferStable

/-! A typed name for the literal free corner in the original Λ/J². -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))

def originalEndRadicalSquareFreeMark : Q :=
  q₂ (Standard.C R M).e

theorem originalEndRadicalSquareFreeMark_mk :
    originalEndRadicalSquareFreeMark k R M = q₂ (Standard.C R M).e := rfl

theorem originalEndRadicalSquareFreeMark_idem :
    originalEndRadicalSquareFreeMark k R M * originalEndRadicalSquareFreeMark k R M =
      originalEndRadicalSquareFreeMark k R M := by
  let e : Λ := (Standard.C R M).e
  let j : Λ →ₐ[k] Q := q₂
  have he : e * e = e := (Standard.C R M).e_idem
  change j e * j e = j e
  exact (map_mul j e e).symm.trans (congrArg j he)

#print axioms originalEndRadicalSquareFreeMark_mk
#print axioms originalEndRadicalSquareFreeMark_idem
end HigherReconstruction.FiniteQuotient.Recognition
end
