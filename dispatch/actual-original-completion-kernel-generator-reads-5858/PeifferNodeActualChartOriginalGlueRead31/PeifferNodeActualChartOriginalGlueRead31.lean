import HigherReconstruction.PeifferNodeCompletedCechWholeDiff31
import HigherReconstruction.PeifferNodeFramedPolynomialGlueExact31

/-! Exact overlap restriction equations for the original formal
Čech generators. Use the whole checked differential and the actual
untwisted maps. No scheme or global-sections assertion is made. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

section ActualTensorCharts
variable (D F A C B : Type*) [CommRing D] [CommRing F] [CommRing B] [Algebra D F] [Algebra D B]
  [AddCommGroup A] [Module D A] [AddCommGroup C] [Module D C]
  (u : (F ⊗[D] A) → (F ⊗[D] B)) (w : (F ⊗[D] C) → (F ⊗[D] B))
  (q : B) (d : ((F ⊗[D] A) × (F ⊗[D] C)) →ₗ[F] (F ⊗[D] B))
  (rd : ∀ z, d z = u z.1 - ((1 : F) ⊗ₜ[D] q) * w z.2)

include rd

private theorem tensorNodeChartOverlapIff31 (z : (F ⊗[D] A) × (F ⊗[D] C)) :
    d z = 0 ↔ u z.1 = ((1 : F) ⊗ₜ[D] q) * w z.2 := by
  rw [rd z, sub_eq_zero]

private theorem tensorNodeOriginalGlueAgrees31
    (L V : Type*) [AddCommGroup L] [Module D L] [AddCommGroup V] [Module D V]
    (i : L →ₗ[D] V) (d₀ : V →ₗ[D] B) (ex : Function.Exact i d₀)
    (e : (F ⊗[D] V) ≃ₗ[F] ((F ⊗[D] A) × (F ⊗[D] C)))
    (hv : d.comp e.toLinearMap = d₀.baseChange F) (a : F) (l : L) :
    u (e (a ⊗ₜ[D] i l)).1 = ((1 : F) ⊗ₜ[D] q) * w (e (a ⊗ₜ[D] i l)).2 := by
  apply (tensorNodeChartOverlapIff31 D F A C B u w q d rd (e (a ⊗ₜ[D] i l))).mp
  have hz : d₀ (i l) = 0 := (ex (i l)).mpr ⟨l,rfl⟩
  calc
    d (e (a ⊗ₜ[D] i l)) = (d₀.baseChange F) (a ⊗ₜ[D] i l) :=
      DFunLike.congr_fun hv (a ⊗ₜ[D] i l)
    _ = a ⊗ₜ[D] d₀ (i l) := LinearMap.baseChange_tmul d₀ a (i l)
    _ = 0 := by rw [hz, TensorProduct.tmul_zero]
end ActualTensorCharts

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

/-- The actual completed Čech kernel condition is the equality
of the two literal restrictions after the original T^j transition. -/
def literalCompletedNodeChartOverlapIff31 (j : ℤ) :=
  @tensorNodeChartOverlapIff31 ↥(cone k) ↥(Formal k) ↥(chartU k) ↥(chartW k) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing (Laurent k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k) (literalNodeRatioShift31 k j)
    (literalCompletedNodeChartDifferenceLinear31 k j)
    (literalCompletedNodeChartDifferenceLinear_apply31 k j)

/-- On every tensor of the original scalar sections, the two
literal chart restrictions agree in the original untwisted frame. -/
def literalCompletedNodeOriginalFixedGlueAgrees31 :=
  @tensorNodeOriginalGlueAgrees31 ↥(cone k) ↥(Formal k) ↥(chartU k) ↥(chartW k) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing (Laurent k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k) (literalNodeRatioShift31 k 0)
    (literalCompletedNodeChartDifferenceLinear31 k 0)
    (literalCompletedNodeChartDifferenceLinear_apply31 k 0)
    ↥(cone k) (Pair k 0)
    (inferInstanceAs (AddCommGroup ↥(cone k))) (inferInstanceAs (Module ↥(cone k) ↥(cone k)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (literalNodeFramedGlue0_31 k) (literalNodeFramedDelta31 k 0)
    (literalNodeFramedGlue0Exact31 k) (literalCompletedNodeUntwistedChartPair31 k)
    (literalCompletedNodeChartWholeDifference31 k 0)

/-- The original line sections obey precisely the positive T
transition on the same completed affine overlap. -/
def literalCompletedNodeOriginalLineGlueAgrees31 :=
  @tensorNodeOriginalGlueAgrees31 ↥(cone k) ↥(Formal k) ↥(chartU k) ↥(chartW k) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing (Laurent k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k) (literalNodeRatioShift31 k 1)
    (literalCompletedNodeChartDifferenceLinear31 k 1)
    (literalCompletedNodeChartDifferenceLinear_apply31 k 1)
    ↥(line k) (Pair k 0)
    (inferInstanceAs (AddCommGroup ↥(line k))) (inferInstanceAs (Module ↥(cone k) ↥(line k)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (literalNodeFramedGlue1_31 k) (literalNodeFramedDelta31 k 1)
    (literalNodeFramedGlue1Exact31 k) (literalCompletedNodeUntwistedChartPair31 k)
    (literalCompletedNodeChartWholeDifference31 k 1)

#print axioms literalCompletedNodeChartOverlapIff31
#print axioms literalCompletedNodeOriginalFixedGlueAgrees31
#print axioms literalCompletedNodeOriginalLineGlueAgrees31
end HigherReconstruction.ResidueDual.Node.Cech
end
