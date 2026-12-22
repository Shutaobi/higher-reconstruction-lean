import HigherReconstruction.PeifferNodeActualCompletedChartKernels31
import HigherReconstruction.PeifferNodeOriginalCechGeneratorKernelReads31

/-! Type-only test of the original completed chart difference and chosen
kernel equivalences. Resolve the two tensor modules symbolically, just
as in the frozen kernel construction, rather than requesting a new
concrete instance at the use of LinearMap.ker. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private abbrev nodeNativeChartPairModule31 {D R A W : Type u}
    [CommRing D] [CommRing R] [AddCommGroup A] [Module D A]
    [AddCommGroup W] [Module D W] (p : D →+* R) :
    letI : Algebra D R := p.toAlgebra
    Module R ((R ⊗[D] A) × (R ⊗[D] W)) := by
  letI : Algebra D R := p.toAlgebra
  infer_instance

private abbrev nodeNativeChartOverlapModule31 {D R L : Type u}
    [CommRing D] [CommRing R] [AddCommGroup L] [Module D L] (p : D →+* R) :
    letI : Algebra D R := p.toAlgebra
    Module R (R ⊗[D] L) := by
  letI : Algebra D R := p.toAlgebra
  infer_instance

private abbrev nodeNativeChartAntiModule31 {k S : Type u}
    [Field k] [CommRing S] [Algebra k S] (r : Reflection k S) :
    Module r.base r.anti := Submodule.module r.anti

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

abbrev LiteralCompletedNodeNativeScalar31 := ↥((reflection k).base)
abbrev LiteralCompletedNodeNativeAnti31 := ↥((reflection k).anti)
abbrev LiteralCompletedNodeNativeChartPair31 := LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k

abbrev literalCompletedNodeNativeChartPairModule31 :
    Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeNativeChartPair31 k) :=
  @nodeNativeChartPairModule31 ↥(cone k) ↥((reflection k).base) ↥(chartU k) ↥(chartW k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (baseEval (reflection k) (formalS k)).toRingHom

abbrev literalCompletedNodeNativeChartOverlapModule31 :
    Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeOverlap31 k) :=
  @nodeNativeChartOverlapModule31 ↥(cone k) ↥((reflection k).base) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥((reflection k).base)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (baseEval (reflection k) (formalS k)).toRingHom

def literalCompletedNodeNativeDeclaredDelta31 (j : ℤ) :
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeNativeChartPair31 k) :=
      literalCompletedNodeNativeChartPairModule31 k
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeOverlap31 k) :=
      literalCompletedNodeNativeChartOverlapModule31 k
    (LiteralCompletedNodeNativeChartPair31 k) →ₗ[LiteralCompletedNodeNativeScalar31 k]
      (LiteralCompletedNodeOverlap31 k) :=
  literalCompletedNodeChartDifferenceLinear31 k j

theorem literalCompletedNodeNativeDeclaredDelta_isSame31 (j : ℤ) :
    HEq (literalCompletedNodeNativeDeclaredDelta31 k j)
      (literalCompletedNodeChartDifferenceLinear31 k j) := HEq.rfl

variable [NeZero (2 : k)]

def literalCompletedNodeNativeDeclaredFixed31 :
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeNativeChartPair31 k) :=
      literalCompletedNodeNativeChartPairModule31 k
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeOverlap31 k) :=
      literalCompletedNodeNativeChartOverlapModule31 k
    (LiteralCompletedNodeNativeScalar31 k) ≃ₗ[LiteralCompletedNodeNativeScalar31 k]
      ↥(LinearMap.ker (literalCompletedNodeNativeDeclaredDelta31 k 0)) :=
  literalCompletedNodeActualFixedReadEquiv31 k

def literalCompletedNodeNativeDeclaredLine31 :
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeNativeAnti31 k) :=
      nodeNativeChartAntiModule31 (reflection k)
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeNativeChartPair31 k) :=
      literalCompletedNodeNativeChartPairModule31 k
    letI : Module (LiteralCompletedNodeNativeScalar31 k) (LiteralCompletedNodeOverlap31 k) :=
      literalCompletedNodeNativeChartOverlapModule31 k
    (LiteralCompletedNodeNativeAnti31 k) ≃ₗ[LiteralCompletedNodeNativeScalar31 k]
      ↥(LinearMap.ker (literalCompletedNodeNativeDeclaredDelta31 k 1)) :=
  literalCompletedNodeActualLineReadEquiv31 k

theorem literalCompletedNodeNativeDeclaredFixed_isSame31 :
    HEq (literalCompletedNodeNativeDeclaredFixed31 k)
      (literalCompletedNodeActualFixedReadEquiv31 k) := HEq.rfl

theorem literalCompletedNodeNativeDeclaredLine_isSame31 :
    HEq (literalCompletedNodeNativeDeclaredLine31 k)
      (literalCompletedNodeActualLineReadEquiv31 k) := HEq.rfl

#print axioms literalCompletedNodeNativeDeclaredDelta_isSame31
#print axioms literalCompletedNodeNativeDeclaredFixed_isSame31
#print axioms literalCompletedNodeNativeDeclaredLine_isSame31
end HigherReconstruction.ResidueDual.Node.Cech
end
