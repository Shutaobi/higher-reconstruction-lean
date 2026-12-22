import HigherReconstruction.PeifferNodeCompletedCechAtom31
import HigherReconstruction.PeifferNodeCompletedCechDiffLinear31
import HigherReconstruction.PeifferNodeCompletedCechPairIso31

/-! The whole linear map on the same actual completed chart rings
is the checked framed original differential. The proof is equality
on all tensor generators, not another definition of the differential. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private theorem tensorNodeDifferenceOfAtoms31 {D F X U W Y : Type*}
    [CommRing D] [CommRing F] [Algebra D F] [AddCommGroup X] [Module D X]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]
    (e : (F ⊗[D] X) ≃ₗ[F] (U × W)) (new : (U × W) →ₗ[F] Y)
    (old : (F ⊗[D] X) →ₗ[F] Y)
    (h : ∀ (a : F) (z : X), new (e (a ⊗ₜ[D] z)) = old (a ⊗ₜ[D] z)) :
    new.comp e.toLinearMap = old := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a z
  exact h a z

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31

/-- Full original completed Čech differential in the actual two
untwisted affine chart coordinates, for every integral frame. -/
theorem literalCompletedNodeChartWholeDifference31 (j : ℤ) :
    (literalCompletedNodeChartDifferenceLinear31 k j).comp
        (literalCompletedNodeUntwistedChartPair31 k).toLinearMap =
      (literalNodeFramedDelta31 k j).baseChange (Formal k) := by
  refine tensorNodeDifferenceOfAtoms31
    (literalCompletedNodeUntwistedChartPair31 k)
    (literalCompletedNodeChartDifferenceLinear31 k j)
    ((literalNodeFramedDelta31 k j).baseChange (Formal k)) ?_
  intro a z
  rw [literalCompletedNodeUntwistedChartPair_tmul31 k a z,
    literalCompletedNodeChartDifferenceLinear_apply31,
    LinearMap.baseChange_tmul, literalNodeFramedDelta_apply31]
  exact literalCompletedNodeChartDiffOnAtom31 k j a
    (literalNodeUntwistedChartPair31 k z).1 (literalNodeUntwistedChartPair31 k z).2

/-- The same whole arrow is identified with the frozen twisted-row
map after its own original frame, not with a substitute complex. -/
theorem literalCompletedNodeChartWholeSameDelta31 (j : ℤ) :
    (literalCompletedNodeChartDifferenceLinear31 k j).comp
        (literalCompletedNodeUntwistedChartPair31 k).toLinearMap =
      ((delta k j).baseChange (Formal k)).comp
        ((literalNodeChartFrames31 k j).toLinearMap.baseChange (Formal k)) :=
  (literalCompletedNodeChartWholeDifference31 k j).trans
    (literalCompletedNodeFrame_delta31 k j).symm

#print axioms literalCompletedNodeChartWholeDifference31
#print axioms literalCompletedNodeChartWholeSameDelta31
end HigherReconstruction.ResidueDual.Node.Cech
end
