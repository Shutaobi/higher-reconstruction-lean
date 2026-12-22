import D5ActualWholeCentralSameOriginalCech
import D5ActualSameOriginalCechGlobalAlgebra
import D5ActualSameOriginalCechGlobalMark
import D5ActualPublishedCentralCechHZero

/-! The two actual routes to the original whole central surface
give the same global marked End algebra over its true central
contraction ring, on the same fixed chosen U. The local frame
inputs witness the supplied bundles, not arbitrary new summands. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc Moment.Transfer.GeometryMap.Reduction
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

def actualCentralEndAlgEquiv :
    let a := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (centralRing K) (End V₀) := nativeActualGlobalEndBaseAlgebra a V₀
    letI : Algebra (centralRing K) (End Vt) := nativeActualGlobalEndBaseAlgebra a Vt
    End V₀ ≃ₐ[centralRing K] End Vt :=
  P.asCechComparison.globalEndAlgEquiv (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀) (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft)

def actualCentralOrigZeroMark (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) : End V₀ :=
  actualPulledOriginalMark_global
    (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral)
    P.asCechComparison.same P.asCechComparison.first j p (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀)

def actualCentralTimeMark (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) : End Vt :=
  actualPulledOriginalMark_global
    (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral)
    P.asCechComparison.same P.asCechComparison.second j p (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft)

theorem actualCentralEndAlgEquiv_preserves_original_mark
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) :
    P.actualCentralEndAlgEquiv f₀ ft (P.actualCentralOrigZeroMark f₀ j p) = P.actualCentralTimeMark ft j p :=
  P.asCechComparison.globalEndRingEquiv_preserves_oldMark (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀) (nativeD5PublishedCentralCechFaces K c i hi Vt ft)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft) j p

#print axioms actualCentralEndAlgEquiv
#print axioms actualCentralEndAlgEquiv_preserves_original_mark
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
