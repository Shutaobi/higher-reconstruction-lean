import HROriginalKMClosedVNilPairSupport
import HROriginalKMClosedVActualPairCommonRatio
import HROriginalKMClosedVActualLongPairLocalization

/-! Both original independent projections have zero nil restriction
on a long overlap, and the outside whole charts are already reduced.
This gives vanishing on all other ordered Čech entries. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem kill_after_unit {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (n v : A) (h : n*v=0) (hv : IsUnit (f v)) : f n = 0 := by
  have h₀ : f n * f v = 0 := by rw [← f.map_mul, h, f.map_zero]
  exact hv.mul_left_inj.mp (h₀.trans (zero_mul _).symm)

theorem closedVNil_pair_snd_far (r s : Fin 5) (h : r.val+1 < s.val) :
    originalSixFieldPairSnd K c i hi (residue c) (some r) (some s)
      (originalClosedVNilGenerator K c i hi s) = 0 := by
  let E := closedVActualLongPairLocalization K c i hi r s h
  let f := originalSixFieldPairFst K c i hi (residue c) (some r) (some s)
  let g := originalSixFieldPairSnd K c i hi (residue c) (some r) (some s)
  let d := closedVActualTorusMark K c i hi r
  have hRead : E (f d) = algebraMap _ _ d := closedVActualLongPairLocalization_fst K c i hi r s h d
  have hUnit : IsUnit (algebraMap (ClosedVField K c i hi r) (Localization.Away d) d) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hf : IsUnit (f d) := by
    have h₁ := hUnit.map E.symm.toRingHom
    change IsUnit (E.symm (algebraMap _ _ d)) at h₁
    rw [← hRead, RingEquiv.symm_apply_apply] at h₁
    exact h₁
  have hs : IsUnit (g (originalClosedVFibre_v K c i hi s)) := by
    rw [← closedVActualPairCommonRatio K c i hi r s]
    exact hf
  exact kill_after_unit g _ _ (originalClosedV_nil_times_v K c i hi s) hs

theorem closedVNilGenerator_zero : originalClosedVNilGenerator K c i hi 0 = 0 := by
  let E := closedVActualFibreEquiv K c i hi 0
  have hn : E (originalClosedVNilGenerator K c i hi 0) = E 0 := by
    rw [E.map_zero]
    change closedVActualFibreEquiv K c i hi 0 (originalClosedVNilGenerator K c i hi 0) = _
    rw [originalClosedVNilGenerator_read]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  exact E.injective hn

theorem closedVNilGenerator_four : originalClosedVNilGenerator K c i hi 4 = 0 := by
  let E := closedVActualFibreEquiv K c i hi 4
  have hn : E (originalClosedVNilGenerator K c i hi 4) = E 0 := by
    rw [E.map_zero]
    change closedVActualFibreEquiv K c i hi 4 (originalClosedVNilGenerator K c i hi 4) = _
    rw [originalClosedVNilGenerator_read]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  exact E.injective hn

#print axioms closedVNil_pair_snd_far
#print axioms closedVNilGenerator_zero
#print axioms closedVNilGenerator_four
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
