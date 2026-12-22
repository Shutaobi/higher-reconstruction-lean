import HigherReconstruction.HR67RingHomIdempotentMixedKernel
import HigherReconstruction.HR67OriginalEndRadicalSquareFreeMark

/-! One actual mixed corner lands in the original square-zero layer.
The other direction and the stable quotient kernel are separate. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "v₀" => (originalEndRadicalSquareFreeMark k R M)

theorem originalEndRadicalSquare_mixedRight_mem_arrowLayer
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) (z : Q) :
    v₀ * z * (1 - v₀) ∈ D.originalArrowLayer := by
  let f : Q →+* (Option Unit → k) := AlgHom.toRingHom D.radicalSquareRead
  have hv : v₀ * v₀ = v₀ := originalEndRadicalSquareFreeMark_idem k R M
  have h : v₀ * z * (1 - v₀) ∈ RingHom.ker f :=
    ringHom_idempotent_mixedRight_mem_ker f v₀ z hv
  have h₀ : f (v₀ * z * (1 - v₀)) = 0 := RingHom.mem_ker.mp h
  change v₀ * z * (1 - v₀) ∈ LinearMap.ker D.radicalSquareRead.toLinearMap
  exact LinearMap.mem_ker.mpr h₀

#print axioms originalEndRadicalSquare_mixedRight_mem_arrowLayer
end HigherReconstruction.FiniteQuotient.Recognition
end
