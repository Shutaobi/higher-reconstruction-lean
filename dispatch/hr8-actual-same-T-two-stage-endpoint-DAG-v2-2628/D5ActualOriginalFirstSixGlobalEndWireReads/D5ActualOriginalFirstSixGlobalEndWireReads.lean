import D5ActualGlobalEndTensorScalarRead
import D5ActualOriginalSixCechOverlapData
import D5ActualOriginalSixGlobalBaseScalarReads

/-! Extract the actual first-end scalar readback in the same wire
and disk algebra dictionaries used by the literal marked completion
endpoint, preserving the exact global End isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5FirstArcHZeroOverWireReads
    {T₀ : (literalSixChartScheme K).Modules} {T₁ : (originalSixArcGlued K c).Modules}
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a)) :
    letI := originalWireArcDiskAlgebra c
    ∀ {C : NativeActualCechPullbackData (originalSixArcToOld K c) (nativeD5OriginalSixOrderedAtlas K) T₀ T₁
        (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
        (nativeActualContractionGammaHom (nativeD5SixArcToActualDisk K c i hi))}
      {P : NativeActualCechLocalizedFaces (nativeD5OriginalSixOrderedAtlas K) T₀},
      NativeActualGlobalHZeroWithRead C P →
        NativeActualGlobalEndTensorScalarRead (originalSixArcToOld K c) T₀ T₁
          (originalWireGammaCartan (literalSixChartToFirst K ≫ toOriginalHypersurface K))
          (originalArcGammaDisk c (originalSixArcContraction K c i hi)) := by
  letI := originalWireArcDiskAlgebra c
  intro C P H
  have same := funext (nativeD5ArcSixOrderedAtlas_inverse K c)
  let Q := Eq.mp (congrArg (fun V => NativeActualCechLocalizedFaces V T₁) same)
    (nativeD5ArcSixLocalizedFaces K c T₁ point₁)
  let overlap := Eq.mp (congrArg (fun V => ∀ s t : Intersection 6 0, NativeOriginalAtlasOverlapData T₁
    (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t)) same)
    (nativeD5ArcSixCechZeroOverlap K c T₁ point₁)
  exact (NativeActualGlobalEndTensorScalarRead.ofCechHZero H Q
    (nativeD5OriginalSixOrderedAtlas_cover K) overlap).congrScalars
      (nativeD5SixToActualCartan_gamma_reads K)
      (nativeD5SixArcToActualDisk_gamma_reads K c i hi)

#print axioms nativeD5FirstArcHZeroOverWireReads
end HigherReconstruction.D5ActualAffine
end
