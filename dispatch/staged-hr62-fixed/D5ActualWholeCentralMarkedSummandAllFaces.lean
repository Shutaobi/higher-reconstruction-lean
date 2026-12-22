import D5ActualWholeCentralReadsAllOldEnd
import D5ActualRelativeMarkedSummandAffineBaseChange
import D5ActualOriginalEndReadsOnEveryFace

/-! Apply split descent to the authentic original-end maps along both
known routes to the same whole central surface. Each chosen original
summand and each prescribed target image keep their literal marking. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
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

theorem actualCentralTimeMarkedSummand_affine_nonempty
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (e : End U) (A : NativeActualMarkedModuleSummand U e)
    (Q : NativeActualMarkedModuleSummand Vt (P.actualCentralTimeEndHom ft e))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualRelativeSectionUnit.IsActualAffineBaseChange
      ((nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).onOriginalMarkedSummand A Q)
      (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  let η := nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral
  have h := η.originalEndThroughActualCoverHom_intertwinesMarkAt_nonempty
    P.asCechComparison.same P.asCechComparison.second (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft) e s hs
  exact η.onOriginalMarkedSummand_isActualAffineBaseChange _ A Q
    (P.asCechComparison.second s hs) h

theorem actualCentralOrigZeroMarkedSummand_affine_nonempty
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (e : End U) (A : NativeActualMarkedModuleSummand U e)
    (Q : NativeActualMarkedModuleSummand V₀ (P.actualCentralOrigZeroEndHom f₀ e))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualRelativeSectionUnit.IsActualAffineBaseChange
      ((nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral).onOriginalMarkedSummand A Q)
      (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  have h := η.originalEndThroughActualCoverHom_intertwinesMarkAt_nonempty
    P.asCechComparison.same P.asCechComparison.first (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀) e s hs
  exact η.onOriginalMarkedSummand_isActualAffineBaseChange _ A Q
    (P.asCechComparison.first s hs) h

#print axioms actualCentralTimeMarkedSummand_affine_nonempty
#print axioms actualCentralOrigZeroMarkedSummand_affine_nonempty
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
