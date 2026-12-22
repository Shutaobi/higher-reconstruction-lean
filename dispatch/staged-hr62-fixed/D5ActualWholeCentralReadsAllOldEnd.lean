import D5ActualWholeCentralSameOriginalEndAlgebra
import D5ActualSameOriginalCechGlobalOldEnd

/-! The two genuine whole-central paths read all actual original U
arrows and vertices via the same map on End(U). In particular no
spin swap or opposite orientation is introduced by this branch. -/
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

def actualCentralOrigZeroEndHom : End U →+* End V₀ :=
  (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral).originalEndThroughActualCoverHom
    P.asCechComparison.same P.asCechComparison.first (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀)

def actualCentralTimeEndHom : End U →+* End Vt :=
  (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).originalEndThroughActualCoverHom
    P.asCechComparison.same P.asCechComparison.second (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft)

theorem actualCentralEndAlgEquiv_reads_all_oldEnd (f : End U) :
    P.actualCentralEndAlgEquiv f₀ ft (P.actualCentralOrigZeroEndHom f₀ f) = P.actualCentralTimeEndHom ft f :=
  P.asCechComparison.globalEndRingEquiv_preserves_all_oldEnd (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀) (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft) f

theorem actualCentralTimeEndHom_reads_original_free
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) :
    P.actualCentralTimeEndHom ft (p ≫ j) = P.actualCentralTimeMark ft j p :=
  (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).originalEndThroughActualCoverHom_mark
    P.asCechComparison.same P.asCechComparison.second (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft) j p

#print axioms actualCentralOrigZeroEndHom
#print axioms actualCentralTimeEndHom
#print axioms actualCentralEndAlgEquiv_reads_all_oldEnd
#print axioms actualCentralTimeEndHom_reads_original_free
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
