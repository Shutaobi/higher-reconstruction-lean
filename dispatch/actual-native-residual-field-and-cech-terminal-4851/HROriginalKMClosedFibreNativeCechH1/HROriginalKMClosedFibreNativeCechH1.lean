import HROriginalKMClosedNativeRemainderAllFieldTests
import HROriginalKMClosedFibrePairNilBoth
import HROriginalKMCechFieldBranch

/-! Exact degree-one affine Čech vanishing on the original,
nonreduced closed fibre. The cocycle is tested on the actual
finite affine intersections; the coboundary uses the actual
original ring pullbacks, including all nilpotent corrections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
open HigherReconstruction.HROriginalKMCechFieldBranch
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedCechOutputPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

theorem closedNativeActualRemainder_vv_nil (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    (a b : Fin 5) (hab : a<b) :
    IsNilpotent ((closedNativeActualRemainder K c i hi z w.sections).vv a b hab) := by
  let Q := originalSixFieldPair K c i hi (residue c) (some a) (some b)
  letI : CommRing Q := actualClosedCechOutputPairRing K c i hi (some a) (some b)
  let x : Q := (closedNativeActualRemainder K c i hi z w.sections).vv a b hab
  apply nilpotent_of_all_residue_tests x
  intro p
  letI : p.asIdeal.IsPrime := p.isPrime
  exact closedNativeActualRemainder_vv_field K c i hi z n w a b hab (algebraMap Q p.asIdeal.ResidueField)

theorem closedNativeActualRemainder_sixth_nil (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections) (a : Fin 5) :
    IsNilpotent ((closedNativeActualRemainder K c i hi z w.sections).sixth a) := by
  let Q := originalSixFieldPair K c i hi (residue c) (some a) none
  letI : CommRing Q := actualClosedCechOutputPairRing K c i hi (some a) none
  let x : Q := (closedNativeActualRemainder K c i hi z w.sections).sixth a
  apply nilpotent_of_all_residue_tests x
  intro p
  letI : p.asIdeal.IsPrime := p.isPrime
  exact closedNativeActualRemainder_sixth_field K c i hi z n w a (algebraMap Q p.asIdeal.ResidueField)

private theorem quotientEq_of_difference_member {A : Type u} [CommRing A]
    (I : Ideal A) (x y : A) (h : x-y ∈ I) : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
  have hzero := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr h
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

theorem publishedClosedFibre_nativeCechH1_zero (z : ActualClosedFibreCechOne K c i hi)
    (hz : PublishedClosedFibreAffineCocycle K c i hi z) :
    ∃ v : ActualClosedFibreCechZero K c i hi,
      (∀ a b (hab : a<b), actualClosedFibreCechVV K c i hi v a b = z.vv a b hab) ∧
      (∀ a, actualClosedFibreCechSixth K c i hi v a = z.sixth a) := by
  obtain ⟨n,⟨w⟩⟩ := closedNativeNormalizationActualCochain_from_cocycle K c i hi z hz
  apply actualClosedFibreCech_lift_difference K c i hi z w.sections
  · intro a b hab
    apply quotientEq_of_difference_member
    exact originalClosedFibrePair_nil_mem_first K c i hi a (some b)
      ((closedNativeActualRemainder K c i hi z w.sections).vv a b hab)
      (closedNativeActualRemainder_vv_nil K c i hi z n w a b hab)
  · intro a b hab
    apply quotientEq_of_difference_member
    exact originalClosedFibrePair_nil_mem_second K c i hi a b
      ((closedNativeActualRemainder K c i hi z w.sections).vv a b hab)
      (closedNativeActualRemainder_vv_nil K c i hi z n w a b hab)
  · intro a
    apply quotientEq_of_difference_member
    exact originalClosedFibrePair_nil_mem_first K c i hi a none
      ((closedNativeActualRemainder K c i hi z w.sections).sixth a)
      (closedNativeActualRemainder_sixth_nil K c i hi z n w a)

#print axioms closedNativeActualRemainder_vv_nil
#print axioms closedNativeActualRemainder_sixth_nil
#print axioms publishedClosedFibre_nativeCechH1_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
