import D5ActualOriginalSixCechFromAffineUnits
import D5ActualOriginalSixAffineTensorApplicability
import D5ActualCechPullbackInclusionFromAffineUnit

/-! The first actual arc fixture reads the inclusion of the same given
original O summand. This is the Cartan-to-disk chart square of 2577,
applied to the actual affine tensor input for the original bundle
and its specified section unit. It does not choose a new arc summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5FirstSixCech_originalInclusion_reads
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (η : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (aff : η.AffineLocalTensorInput)
    (j : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (s : Finset (Fin 6)) (hs : s.Nonempty)
    (r : chartRing (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) :
    letI := originalWireArcDiskAlgebra c
    let g := originalSixArcToOld K c
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    let h := nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η aff
    let C := nativeD5FirstSixCechPullbackFromAffineUnit K c i hi T₀ T₁ η h
    (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) =
      (C.pullSection s hs).sections (j.val.app (op W) r) := by
  letI := originalWireArcDiskAlgebra c
  exact NativeActualCechPullbackData.ofAffineUnit_reads_pulledInclusion η
    (nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η aff)
    (nativeD5FirstArcSixFiniteOuterRingSquare K c i hi) j s hs r

#print axioms nativeD5FirstSixCech_originalInclusion_reads
end HigherReconstruction.D5ActualAffine
end
