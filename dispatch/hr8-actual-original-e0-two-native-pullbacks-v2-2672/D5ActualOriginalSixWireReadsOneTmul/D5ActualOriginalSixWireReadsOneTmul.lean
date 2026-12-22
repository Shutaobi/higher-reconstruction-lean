import D5ActualOriginalFirstSixGlobalEndWireReads
import D5ActualGlobalEndTensorScalarReadOneTmul

/-! Read any old endomorphism through the exact same first arc
comparison, before and after naming the old wire and disk scalars.
No step changes the isomorphism on the actual old e₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
open HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5FirstArcHZeroOverWireReads_one_tmul
    {T₀ : (literalSixChartScheme K).Modules} {T₁ : (originalSixArcGlued K c).Modules}
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a)) :
    letI := originalWireArcDiskAlgebra c
    ∀ {C : NativeActualCechPullbackData (originalSixArcToOld K c) (nativeD5OriginalSixOrderedAtlas K) T₀ T₁
        (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
        (nativeActualContractionGammaHom (nativeD5SixArcToActualDisk K c i hi))}
      {P : NativeActualCechLocalizedFaces (nativeD5OriginalSixOrderedAtlas K) T₀}
      (H : NativeActualGlobalHZeroWithRead C P) (x : End T₀),
      (letI : Algebra (OriginalParameters K) (End T₀) := nativeActualGlobalEndBaseAlgebra
          (originalWireGammaCartan (literalSixChartToFirst K ≫ toOriginalHypersurface K)) T₀
       (nativeD5FirstArcHZeroOverWireReads K c i hi point₁ H).ringIso
          ((1 : Base K) ⊗ₜ[OriginalParameters K] x)) =
      (letI : Algebra (OriginalParameters K) (End T₀) :=
        nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
       H.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] x)) := by
  letI := originalWireArcDiskAlgebra c
  intro C P H x
  have same := funext (nativeD5ArcSixOrderedAtlas_inverse K c)
  let Q := Eq.mp (congrArg (fun V => NativeActualCechLocalizedFaces V T₁) same)
    (nativeD5ArcSixLocalizedFaces K c T₁ point₁)
  let overlap := Eq.mp (congrArg (fun V => ∀ s t : Intersection 6 0, NativeOriginalAtlasOverlapData T₁
      (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t)) same)
    (nativeD5ArcSixCechZeroOverlap K c T₁ point₁)
  let F := NativeActualGlobalEndTensorScalarRead.ofCechHZero H Q
    (nativeD5OriginalSixOrderedAtlas_cover K) overlap
  exact F.congrScalars_one_tmul
    (nativeD5SixToActualCartan_gamma_reads K) (nativeD5SixArcToActualDisk_gamma_reads K c i hi) x

#print axioms nativeD5FirstArcHZeroOverWireReads_one_tmul
end HigherReconstruction.D5ActualAffine
end
