import D5ActualRelativeSectionUnitCanonicalComposite
import D5ActualRelativeCanonicalComparisonMarkedOnOpen
import D5ActualWholeCentralSameOriginalCech

/-! The whole central surface from the original zero-Cartan pullback
and the whole central surface from the literal completed t-cut carry
isomorphic copies of the same chosen U. The four actual pullback
units are used, with their ordinary canonical universal properties.
The resulting genuine sheaf isomorphism has the exact already
verified affine comparison on every original finite intersection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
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

structure CanonicalStages : Prop where
  oldZero : P.oldZero.IsCanonicalPullbackUnit
  zeroToCentral : P.zeroToCentral.IsCanonicalPullbackUnit
  oldToCompleted : P.oldToCompleted.IsCanonicalPullbackUnit
  completedToCentral : P.completedToCentral.IsCanonicalPullbackUnit

abbrev sameOriginalOriginBundleUnit :=
  nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral

abbrev sameOriginalTimeBundleUnit :=
  nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral

theorem sameOriginalOriginBundleUnit_isCanonical (H : P.CanonicalStages) :
    P.sameOriginalOriginBundleUnit.IsCanonicalPullbackUnit :=
  NativeActualRelativeSectionUnit.transport_isCanonicalPullbackUnit
    (publishedWholeCentralToOldZero_reads_old K c i hi)
    (P.oldZero.alongComposite P.zeroToCentral)
    (P.oldZero.alongComposite_isCanonicalPullbackUnit P.zeroToCentral H.oldZero H.zeroToCentral)

theorem sameOriginalTimeBundleUnit_isCanonical (H : P.CanonicalStages) :
    P.sameOriginalTimeBundleUnit.IsCanonicalPullbackUnit :=
  P.oldToCompleted.alongComposite_isCanonicalPullbackUnit P.completedToCentral
    H.oldToCompleted H.completedToCentral

def actualCentralSameOriginalBundleIso (H : P.CanonicalStages) : V₀ ≅ Vt :=
  P.sameOriginalOriginBundleUnit.canonicalComparison P.sameOriginalTimeBundleUnit
    (P.sameOriginalOriginBundleUnit_isCanonical H) (P.sameOriginalTimeBundleUnit_isCanonical H)

theorem actualCentralSameOriginalBundleIso_reads_original_face (H : P.CanonicalStages)
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s
    let W' := (publishedWholeCentralToOld K c i hi) ⁻¹ᵁ W
    ((P.actualCentralSameOriginalBundleIso H).hom.val.app (op W')).hom =
      (actualSameOriginalAffinePullbackIso W P.sameOriginalOriginBundleUnit P.sameOriginalTimeBundleUnit
        (P.asCechComparison.first s hs) (P.asCechComparison.second s hs)).toLinearMap :=
  NativeActualRelativeSectionUnit.canonicalComparison_hom_app_eq_affine
    P.sameOriginalOriginBundleUnit P.sameOriginalTimeBundleUnit
    (P.sameOriginalOriginBundleUnit_isCanonical H) (P.sameOriginalTimeBundleUnit_isCanonical H)
    _ (P.asCechComparison.first s hs) (P.asCechComparison.second s hs)

#print axioms actualCentralSameOriginalBundleIso
#print axioms actualCentralSameOriginalBundleIso_reads_original_face
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
