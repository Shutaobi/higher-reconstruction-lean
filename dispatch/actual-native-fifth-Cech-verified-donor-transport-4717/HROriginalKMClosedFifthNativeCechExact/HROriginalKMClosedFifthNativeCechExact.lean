import HROriginalKMClosedFifthNativeCechReads
import HROriginalKMClosedFibreCechAffineCocycle
import HROriginalKMClosedFifthAnchoredLaurentCech

/-! Restriction of a genuine original closed-fibre affine-test
cocycle to the fifth normalization component is an explicit
Čech boundary on its actual six inverse opens. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedVSpecialization HROriginalKMClosedAdjacentVPair HROriginalKMOriginalFieldFibrePairs
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def fifthNativeRestrictedCech (z : ActualClosedFibreCechOne K c i hi)
    (hz : PublishedClosedFibreAffineCocycle K c i hi z) : ClosedFifthAnchoredLaurentCechOne K where
  vv := fun r t h => fifthClosedTorusPairRead K c i hi (some r) (some t) (z.vv r t h)
  toLeft := fun r => fifthClosedTorusPairRead K c i hi (some r) none (z.sixth r)
  rightPair := closedVTranslatedOverlapRead K c i hi (z.vv 2 3 (by decide))
  rightPair_reads := fifthClosedTorusPairRead_right K c i hi _
  anchor := by
    intro r t h
    have e := hz.toSixth r t h (fifthClosedTorusTest K c i hi (some r))
      (fifthClosedTorusTest K c i hi (some t)) (fifthClosedTorusTest K c i hi none)
      (fifthClosedTorusTest_agrees K c i hi (some r) (some t))
      (fifthClosedTorusTest_agrees K c i hi (some t) none)
    have ep := congrArg (closedOrdinaryLaurentLineEquiv K).symm e
    rw [map_add] at ep
    exact ep

theorem fifthNativeRestrictedCech_exact
    (z : ActualClosedFibreCechOne K c i hi) (hz : PublishedClosedFibreAffineCocycle K c i hi z) :
    ∃ (L R₂ R₃ : Polynomial K) (T : Fin 5 → ClosedVReferenceTorus K),
      T 2 = closedVReferenceNegative K R₂ ∧
      T 3 = closedVReferenceNegative K R₃ ∧
      R₃-R₂ = closedVTranslatedOverlapRead K c i hi (z.vv 2 3 (by decide)) ∧
      (∀ r t (ht : r<t), T t-T r = fifthClosedTorusPairRead K c i hi (some r) (some t) (z.vv r t ht)) ∧
      ∀ r, closedVReferenceRead K L - T r = fifthClosedTorusPairRead K c i hi (some r) none (z.sixth r) :=
  closedFifthAnchoredLaurentCech_exact K (fifthNativeRestrictedCech K c i hi z hz)

#print axioms fifthNativeRestrictedCech_exact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
