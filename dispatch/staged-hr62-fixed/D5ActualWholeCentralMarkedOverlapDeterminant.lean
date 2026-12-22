import D5ActualWholeCentralMarkedSummandAllFaces
import D5ActualRelativeAffineFrameDeterminant

/-! The determinant of the two induced genuine overlap transitions
is the same along the actual old-zero and completed-time routes. The
same old marked summand, ordered source frames and original app map
are used in both terms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u v
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))

abbrev actualCentralMarkedOldOverlap (K : Type u) [Field K] [CharZero K]
    (s : Finset (Fin 6)) : (independentOldRawScheme K).Opens :=
  nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s

theorem actualCentralMarkedOverlapDet_agrees
    {I : Type v} [Fintype I] [DecidableEq I]
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (e : End U) (A : NativeActualMarkedModuleSummand U e)
    (Q₀ : NativeActualMarkedModuleSummand V₀ (P.actualCentralOrigZeroEndHom f₀ e))
    (Qt : NativeActualMarkedModuleSummand Vt (P.actualCentralTimeEndHom ft e))
    (s : Finset (Fin 6)) (hs : s.Nonempty)
    (b b' : Module.Basis I ((independentOldRawScheme K).presheaf.obj (op (actualCentralMarkedOldOverlap K s)))
      (chartSections (actualCentralMarkedOldOverlap K s) A.summand)) :
    let W := actualCentralMarkedOldOverlap K s
    let α := (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral).onOriginalMarkedSummand A Q₀
    let β := (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).onOriginalMarkedSummand A Qt
    let hα := P.actualCentralOrigZeroMarkedSummand_affine_nonempty f₀ e A Q₀ s hs
    let hβ := P.actualCentralTimeMarkedSummand_affine_nonempty ft e A Qt s hs
    (actualOrderedFrameTransition (α.originalAffineExtendedFrame W hα b)
      (α.originalAffineExtendedFrame W hα b')).det =
      (actualOrderedFrameTransition (β.originalAffineExtendedFrame W hβ b)
        (β.originalAffineExtendedFrame W hβ b')).det := by
  let W := actualCentralMarkedOldOverlap K s
  let α := (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral).onOriginalMarkedSummand A Q₀
  let β := (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).onOriginalMarkedSummand A Qt
  exact (α.originalAffineExtendedFrame_transition_det W
    (P.actualCentralOrigZeroMarkedSummand_affine_nonempty f₀ e A Q₀ s hs) b b').trans
      (β.originalAffineExtendedFrame_transition_det W
        (P.actualCentralTimeMarkedSummand_affine_nonempty ft e A Qt s hs) b b').symm

#print axioms actualCentralMarkedOverlapDet_agrees
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
