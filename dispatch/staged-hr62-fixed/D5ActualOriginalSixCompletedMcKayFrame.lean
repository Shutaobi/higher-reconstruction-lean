import D5ActualOriginalSixCompletedPointedActualFlat
import D5ActualPointedMcKayFrame
import HigherReconstruction.GLTriple
import HigherReconstruction.FVGerm

/-! The actual completed End(T₂) has the lifted McKay frame on the
same originally marked summands. The two extra mathematical inputs
are their marking on the common central fibre and finiteness of this
actual End algebra. Finiteness is proper coherent pushforward on
the actual contraction, not Cartan-flatness or finiteness of charts.
The central Basic input is the *marked* McKay identification, not
the conclusion on the completed target. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Moment.Transfer Moment.Transfer.GeometryMap.Reduction
open GenericDoubleRoot Weyl Singular ChartLift Cech
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMArcManuscriptCoordinates HROriginalKMOriginalArcChartCompletedRings
open scoped TensorProduct
universe u
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg local_ring
attribute [local instance high] Algebra.toModule
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSixActualCompleted_mckay_of_sameCentralFrame
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
    (finite :
      letI : Algebra (Local.BaseRing c) (End T₂) :=
        nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
      Module.Finite (Local.BaseRing c) (End T₂))
    (v : Option Moment.V → End T₀) (idem : ∀ j, v j * v j = v j)
    (basic :
      letI : Algebra (Ambient K) (End T₀) := originalWireEndManuscriptAmbientAlgebra i
        (literalSixChartToFirst K ≫ toOriginalHypersurface K) T₀
      Summands.Basic (fun j => (1 : centralRing K) ⊗ₜ[Ambient K] v j)) :
    let pointed := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented
    Restriction.McKay (pointed.choose ∘ v) := by
  letI : Algebra (Local.BaseRing c) (End T₂) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
  letI : Algebra (Ambient K) (End T₀) := originalWireEndManuscriptAmbientAlgebra i
    (literalSixChartToFirst K ≫ toOriginalHypersurface K) T₀
  letI : Module.Finite (Local.BaseRing c) (End T₂) := finite
  let pointed := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented
  exact Pointed.mckay_of_actual_centralBasic pointed.choose_spec.choose
    (Local.in_maximal c _ List.mem_cons_self) v idem basic

#print axioms nativeD5OriginalSixActualCompleted_mckay_of_sameCentralFrame
end HigherReconstruction.D5ActualAffine
end
