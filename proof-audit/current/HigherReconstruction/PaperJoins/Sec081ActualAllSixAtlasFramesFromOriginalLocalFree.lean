import HigherReconstruction.PaperJoins.Sec081ActualSameChosenSheafFramesFromCanonicalPullback
import D5ActualWholeCentralSameOriginalCech
import D5ActualPublishedCompletedIsoCechFixture
import D5ActualIndependentOldChosenBundleScalars

/-! One original locally finite free chosen U, and the actual units on
both routes and the literal arc, give all local frames occurring in
the original same-P comparison. Both point₂ and D.point can use the
one and the same resulting frame theorem. No section basis on a whole
affine window or completed cartesian base-change conclusion is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalPublishedCentralCut
universe u
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T₁ : (originalSixArcGlued K c).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

set_option maxHeartbeats 1800000 in
/-- Six independent chart-frame assumptions become six reads of one
literal source property, along the actual existing canonical units. -/
theorem nativeD5OriginalChosenAllAtlasPointwiseFrames81
    (A : NativeActualStacks03DOPullbackFrames81.{u})
    (old : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c)
      (nativeD5IndependentOldTransportedBundle K U) T₁)
    (hc₁ : η₁.IsCanonicalPullbackUnit)
    (P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
    (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
    (ht : P.completedToCentral.IsCanonicalPullbackUnit)
    (h₀ : P.oldZero.IsCanonicalPullbackUnit)
    (h'₀ : P.zeroToCentral.IsCanonicalPullbackUnit) :
    (∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalSixOrderedAtlas K a)) ∧
    (∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a)) ∧
    (∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a)) ∧
    (∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a)) ∧
    (∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a)) ∧
    (∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)) := by
  have t₀ := nativeActualTransportPointwiseFrames_top (nativeToIndependentOldRawIso K) old
  have t₁ := nativeActualPointwiseFrames_of_canonicalPullback81 A η₁ hc₁ t₀
  have tp := nativeActualPointwiseFrames_of_canonicalPullback81 A P.oldToCompleted hc old
  have t₂ := nativeActualTransportPointwiseFrames_top (nativeToPublishedIndependentCompleted K c i hi) tp
  have tz := nativeActualPointwiseFrames_of_canonicalPullback81 A P.oldZero h₀ old
  have z := nativeActualPointwiseFrames_of_canonicalPullback81 A P.zeroToCentral h'₀ tz
  have q := nativeActualPointwiseFrames_of_canonicalPullback81 A P.completedToCentral ht tp
  exact ⟨fun _ => t₀.onSubopen le_top, fun _ => t₁.onSubopen le_top,
    fun _ => t₂.onSubopen le_top, fun _ => z.onSubopen le_top,
    fun _ => q.onSubopen le_top, fun _ => tp.onSubopen le_top⟩

#print axioms nativeD5OriginalChosenAllAtlasPointwiseFrames81
end HigherReconstruction.D5ActualAffine
end
