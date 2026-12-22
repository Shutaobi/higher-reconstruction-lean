import HigherReconstruction.PeifferNodeCompletedCechAtom31
import HigherReconstruction.PeifferNodeCompletedCechDiffLinear31
import HigherReconstruction.PeifferNodeCompletedCechPairIso31

/-! The whole completed chart difference is the frozen framed
original differential. Prove equality by induction on the actual
tensor generator, with the base and module arguments fixed once. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private theorem tensorNodeDifferenceOfBaseChangeAtoms31
    (D F X A C Y : Type*) [CommRing D] [CommRing F] [Algebra D F]
    [AddCommGroup X] [Module D X] [AddCommGroup A] [Module D A]
    [AddCommGroup C] [Module D C] [AddCommGroup Y] [Module D Y]
    (e : (F ⊗[D] X) ≃ₗ[F] ((F ⊗[D] A) × (F ⊗[D] C)))
    (new : ((F ⊗[D] A) × (F ⊗[D] C)) →ₗ[F] (F ⊗[D] Y))
    (old : X →ₗ[D] Y)
    (h : ∀ (a : F) (z : X), new (e (a ⊗ₜ[D] z)) = a ⊗ₜ[D] old z) :
    new.comp e.toLinearMap = old.baseChange F := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    change new (e (a ⊗ₜ[D] z)) = old.baseChange F (a ⊗ₜ[D] z)
    rw [LinearMap.baseChange_tmul]
    exact h a z
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

private theorem literalCompletedNodeChartWholeAtom31 (j : ℤ) (a : Formal k) (z : Pair k 0) :
    literalCompletedNodeChartDifferenceLinear31 k j
        (literalCompletedNodeUntwistedChartPair31 k (a ⊗ₜ[cone k] z)) =
      a ⊗ₜ[cone k] literalNodeFramedDelta31 k j z := by
  let x := (literalNodeUntwistedChartPair31 k z).1
  let y := (literalNodeUntwistedChartPair31 k z).2
  have hp : literalCompletedNodeUntwistedChartPair31 k (a ⊗ₜ[cone k] z) =
      (a ⊗ₜ[cone k] x, a ⊗ₜ[cone k] y) :=
    literalCompletedNodeUntwistedChartPair_tmul31 k a z
  rw [hp, literalNodeFramedDelta_apply31]
  exact (literalCompletedNodeChartDifferenceLinear_apply31 k j
    (a ⊗ₜ[cone k] x, a ⊗ₜ[cone k] y)).trans
      (literalCompletedNodeChartDiffOnAtom31 k j a x y)

/-- Full original completed Čech difference in the actual two
untwisted affine charts, for every integral frame. -/
def literalCompletedNodeChartWholeDifference31 (j : ℤ) :=
  @tensorNodeDifferenceOfBaseChangeAtoms31 ↥(cone k) ↥(Formal k) (Pair k 0)
    ↥(chartU k) ↥(chartW k) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalCompletionAlgebra31 k)
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (literalCompletedNodeUntwistedChartPair31 k)
    (literalCompletedNodeChartDifferenceLinear31 k j)
    (literalNodeFramedDelta31 k j) (literalCompletedNodeChartWholeAtom31 k j)

/-- The identical whole arrow is the frozen twisted-row map
after its real frame, on the same completed base. -/
def literalCompletedNodeChartWholeSameDelta31 (j : ℤ) :=
  (literalCompletedNodeChartWholeDifference31 k j).trans
    (literalCompletedNodeFrame_delta31 k j).symm

#print axioms literalCompletedNodeChartWholeDifference31
#print axioms literalCompletedNodeChartWholeSameDelta31
end HigherReconstruction.ResidueDual.Node.Cech
end
