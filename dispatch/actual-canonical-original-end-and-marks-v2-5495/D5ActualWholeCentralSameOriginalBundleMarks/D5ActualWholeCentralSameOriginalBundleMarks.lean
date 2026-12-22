import D5ActualWholeCentralSameOriginalBundleIso
import D5ActualRelativeCanonicalComparisonOriginalEnds

/-! The actual whole central comparison carries both arrows of the
free split and intertwines every pulled original labelled arrow;
these are equalities of sheaf module morphisms on the same scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory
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
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt)) (H : P.CanonicalStages)

theorem actualCentralSameOriginalBundleIso_reads_free_lines
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) :
    let η := P.sameOriginalOriginBundleUnit
    let θ := P.sameOriginalTimeBundleUnit
    let hη := P.sameOriginalOriginBundleUnit_isCanonical H
    let hθ := P.sameOriginalTimeBundleUnit_isCanonical H
    let e := P.actualCentralSameOriginalBundleIso H
    (η.pulledUnitInclusion j ≫ e.hom = θ.pulledUnitInclusion j) ∧
      (e.hom ≫ θ.pullOriginalFreeProjection hθ p = η.pullOriginalFreeProjection hη p) :=
  ⟨NativeActualRelativeSectionUnit.canonicalComparison_reads_free_inclusion
    P.sameOriginalOriginBundleUnit P.sameOriginalTimeBundleUnit
    (P.sameOriginalOriginBundleUnit_isCanonical H) (P.sameOriginalTimeBundleUnit_isCanonical H) j,
   NativeActualRelativeSectionUnit.canonicalComparison_reads_free_projection
    P.sameOriginalOriginBundleUnit P.sameOriginalTimeBundleUnit
    (P.sameOriginalOriginBundleUnit_isCanonical H) (P.sameOriginalTimeBundleUnit_isCanonical H) p⟩

theorem actualCentralSameOriginalBundleIso_reads_originalEnd (f : End U) :
    let η := P.sameOriginalOriginBundleUnit
    let θ := P.sameOriginalTimeBundleUnit
    let hη := P.sameOriginalOriginBundleUnit_isCanonical H
    let hθ := P.sameOriginalTimeBundleUnit_isCanonical H
    let e := P.actualCentralSameOriginalBundleIso H
    η.pullOriginalEndArrow hη f ≫ e.hom = e.hom ≫ θ.pullOriginalEndArrow hθ f :=
  NativeActualRelativeSectionUnit.canonicalComparison_intertwines_originalEndArrow
    P.sameOriginalOriginBundleUnit P.sameOriginalTimeBundleUnit
    (P.sameOriginalOriginBundleUnit_isCanonical H) (P.sameOriginalTimeBundleUnit_isCanonical H) f

#print axioms actualCentralSameOriginalBundleIso_reads_free_lines
#print axioms actualCentralSameOriginalBundleIso_reads_originalEnd
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
