import D5ActualWholeCentralReadsAllOldEnd
import D5ActualOriginalEndThroughActualCoverScalar
import D5ActualWholeCentralOriginalMomentGamma

/-! The actual global End specialization kills the same original
affine CBH coefficients, on both true whole-central paths. All
old arrows/vertices are transported by the previously proved ring
maps. No presentation of an unrelated target algebra is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
variable (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))

theorem actualCentralTimeEndHom_originalMoment_zero (v : Option (Fin 5)) :
    P.actualCentralTimeEndHom ft (nativeActualGlobalEnd_scalarRingHom U (originalKMMomentOnOldGamma K v)) = 0 := by
  let η := nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral
  have read := η.originalEndThroughActualCoverHom_reads_scalar P.asCechComparison.same P.asCechComparison.second
    (nativeD5PublishedCentralCechFaces K c i hi Vt ft) (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft) (originalKMMomentOnOldGamma K v)
  change P.actualCentralTimeEndHom ft (nativeActualGlobalEnd_scalarRingHom U (originalKMMomentOnOldGamma K v)) =
    nativeActualGlobalEnd_scalarRingHom Vt
      ((publishedWholeCentralToOld K c i hi).appTop.hom (originalKMMomentOnOldGamma K v)) at read
  rw [publishedWholeCentral_originalMomentGamma_zero K c i hi v, map_zero] at read
  exact read

theorem actualCentralOrigZeroEndHom_originalMoment_zero (v : Option (Fin 5)) :
    P.actualCentralOrigZeroEndHom f₀ (nativeActualGlobalEnd_scalarRingHom U (originalKMMomentOnOldGamma K v)) = 0 := by
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  have read := η.originalEndThroughActualCoverHom_reads_scalar P.asCechComparison.same P.asCechComparison.first
    (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀) (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀) (originalKMMomentOnOldGamma K v)
  change P.actualCentralOrigZeroEndHom f₀ (nativeActualGlobalEnd_scalarRingHom U (originalKMMomentOnOldGamma K v)) =
    nativeActualGlobalEnd_scalarRingHom V₀
      ((publishedWholeCentralToOld K c i hi).appTop.hom (originalKMMomentOnOldGamma K v)) at read
  rw [publishedWholeCentral_originalMomentGamma_zero K c i hi v, map_zero] at read
  exact read

#print axioms actualCentralTimeEndHom_originalMoment_zero
#print axioms actualCentralOrigZeroEndHom_originalMoment_zero
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
