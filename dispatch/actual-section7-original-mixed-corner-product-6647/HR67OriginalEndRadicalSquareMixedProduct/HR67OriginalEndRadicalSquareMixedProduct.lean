import HigherReconstruction.HR67OriginalEndRadicalSquareMixedLeft
import HigherReconstruction.HR67OriginalEndRadicalSquareMixedRight

/-! The two independently proved mixed arrows multiply to zero in
the same original jet. This reads only actual jet elements, not the
unfolded End quotient element or the stable quotient. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "v₀" => (originalEndRadicalSquareFreeMark k R M)

theorem originalEndRadicalSquare_mixedProduct_zero
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) (u w : Q) :
    ((1 - v₀) * u * v₀) * (v₀ * w * (1 - v₀)) = 0 := by
  let l : Q := (1 - v₀) * u * v₀
  let r : Q := v₀ * w * (1 - v₀)
  change l * r = 0
  have hl : l ∈ D.originalArrowLayer := originalEndRadicalSquare_mixedLeft_mem_arrowLayer D u
  have hr : r ∈ D.originalArrowLayer := originalEndRadicalSquare_mixedRight_mem_arrowLayer D w
  exact D.originalArrowLayer_mul_eq_zero hl hr

#print axioms originalEndRadicalSquare_mixedProduct_zero
end HigherReconstruction.FiniteQuotient.Recognition
