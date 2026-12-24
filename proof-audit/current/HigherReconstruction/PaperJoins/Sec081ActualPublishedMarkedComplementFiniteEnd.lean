import HigherReconstruction.PaperJoins.Sec081ActualPublishedOriginalTimeAtlasFromSameKarMarkDuality
import D5ActualPublishedEndAsNativeAlgEquiv

/-! Finiteness of the literal ordinary End of R⊕M on the same
physical complement, transported from its own named proper coherent
End finiteness. No second chosen NCCR or independent finite End is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HROriginalKMSixCompletedContraction
open Moment.Transfer Moment.Transfer.Extending Moment.Transfer.GeometryMap
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1800000
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
variable (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)

include D in
theorem originalActualPublishedMarkedComplementFiniteEnd81 :
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    Module.Finite (Local.BaseRing c)
      (Module.End (Local.BaseRing c) ((Local.BaseRing c) × M₀)) := by
  intro j₀ p₀ sp M₀
  letI := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi))
    (nativeD5PublishedBundleAsNative K c i hi T)
  letI := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
  letI := D.finiteEnd
  let ψ := nativeD5PublishedEndAsNativeAlgEquiv K c i hi T
  letI : Module.Finite (Local.BaseRing c) (End T) :=
    Module.Finite.of_surjective ψ.symm.toLinearMap ψ.symm.surjective
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  let B := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
  exact Module.Finite.of_surjective B.u.toLinearMap B.u.surjective

#print axioms originalActualPublishedMarkedComplementFiniteEnd81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
