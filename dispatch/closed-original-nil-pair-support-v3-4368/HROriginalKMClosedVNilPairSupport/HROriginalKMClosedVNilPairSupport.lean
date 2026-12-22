import HROriginalKMActualClosedVNilAnnihilator
import HROriginalKMClosedVPairDenominators

/-! The actual closed scheme fibre has no nilpotent contribution
on a long V overlap, a mixed sixth overlap, or the two outside
adjacent overlaps. These are statements in the true pair rings;
a reduced replacement of those rings is never used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
open HROriginalKMSixChartActualPrincipalRings HROriginalKMSixArcPairPrincipal HROriginalKMOriginalFieldFibrePairs
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilPrincChartRing (r : Fin 5) :
    CommRing (originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

local instance closedVNilPrincPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

private theorem closedSixFieldPairFstDen_unit (a b : Option (Fin 5)) :
    IsUnit (originalSixFieldPairFst K c i hi (residue c) a b
      (originalSixFieldPairFstDen K c i hi (residue c) a b)) := by
  let d := originalSixFieldPairFstDen K c i hi (residue c) a b
  have h := originalSixFieldPairFstEquiv_read K c i hi (residue c) a b d
  rw [← h]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map
    (originalSixFieldPairFstEquiv K c i hi (residue c) a b).toRingHom

private theorem actualNil_from_mapped_dvd {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
    (e : A ≃+* T) (f : A →+* B) (d v z : A)
    (hu : IsUnit (f d)) (hd : e v ∣ e d) (hz : z*v=0) : f z=0 := by
  obtain ⟨y,hy⟩ := hd
  have hd' : v ∣ d := ⟨e.symm y, e.injective (by rw [e.map_mul, e.apply_symm_apply]; exact hy)⟩
  have hvu : IsUnit (f v) := isUnit_of_dvd_unit (map_dvd f hd') hu
  have h : f z * f v = 0 := by
    rw [← f.map_mul, hz, f.map_zero]
  exact hvu.mul_left_inj.mp (h.trans (zero_mul _).symm)

theorem closedVNil_pair_fst_v_dvd (r : Fin 5) (b : Option (Fin 5))
    (h : closedVv K ∣ closedVPivotSpecialize K r (originalSixPairFstDen K (some r) b)) :
    originalSixFieldPairFst K c i hi (residue c) (some r) b
      (originalClosedVNilGenerator K c i hi r) = 0 := by
  let d := originalSixFieldPairFstDen K c i hi (residue c) (some r) b
  let v := originalClosedVFibre_v K c i hi r
  let f := originalSixFieldPairFst K c i hi (residue c) (some r) b
  let e := closedVActualFibreEquiv K c i hi r
  have he : e d = closedVHypersurfaceRead K r (closedVPivotSpecialize K r (originalSixPairFstDen K (some r) b)) :=
    closedVActualFibreEquiv_read K c i hi r _
  have hv : e v = closedVHypersurfaceRead K r (closedVv K) := originalClosedVFibre_v_read K c i hi r
  have hqd : e v ∣ e d := by rw [hv, he]; exact map_dvd (closedVHypersurfaceRead K r) h
  exact actualNil_from_mapped_dvd e f d v (originalClosedVNilGenerator K c i hi r)
    (closedSixFieldPairFstDen_unit K c i hi (some r) b) hqd (originalClosedV_nil_times_v K c i hi r)

theorem closedVNil_pair_fst_far (r s : Fin 5) (h : r.val+1 < s.val) :
    originalSixFieldPairFst K c i hi (residue c) (some r) (some s)
      (originalClosedVNilGenerator K c i hi r) = 0 :=
  closedVNil_pair_fst_v_dvd K c i hi r (some s) (closedVSwitchDen_farLeft K r s h)

theorem closedVNil_pair_fst_sixth (r : Fin 5) :
    originalSixFieldPairFst K c i hi (residue c) (some r) none
      (originalClosedVNilGenerator K c i hi r) = 0 := by
  apply closedVNil_pair_fst_v_dvd
  change closedVv K ∣ closedVPivotSpecialize K r (sixthPivotDenominator K r)
  rw [closedVSwitchDen_sixth]
  exact ⟨closedVv K ^ 5, pow_succ' (closedVv K) 5⟩

private theorem closedVNilAtEdge_one_ann :
    originalClosedVNilGenerator K c i hi 1 *
      originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K 1) i hi (residue c) (pAt K 1) = 0 := by
  have h := (originalClosedV_nil_ann_iff K c i hi 1 (closedVp K)).mpr
    (show closedVNilAnn 1 (closedVp K) (closedVq K) ∣ closedVp K from dvd_refl _)
  have w : closedVPivotRestore K 1 (closedVp K) = pAt K 1 := MvPolynomial.eval₂Hom_X' _ _ _
  rwa [w] at h

private theorem closedVNilAtEdge_three_ann :
    originalClosedVNilGenerator K c i hi 3 *
      originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K 3) i hi (residue c) (qAt K 3) = 0 := by
  have h := (originalClosedV_nil_ann_iff K c i hi 3 (closedVq K)).mpr
    (show closedVNilAnn 3 (closedVp K) (closedVq K) ∣ closedVq K from ⟨-1, by
      change closedVq K = -closedVq K * -1; ring⟩)
  have w : closedVPivotRestore K 3 (closedVq K) = qAt K 3 := MvPolynomial.eval₂Hom_X' _ _ _
  rwa [w] at h

theorem closedVNil_pair_outer_left :
    originalSixFieldPairSnd K c i hi (residue c) (some 0) (some 1)
      (originalClosedVNilGenerator K c i hi 1) = 0 := by
  let f := originalSixFieldPairSnd K c i hi (residue c) (some 0) (some 1)
  let y := originalClosedAdjacentPairRight K c i hi 0 (pAt K 1)
  have hy : IsUnit y := isUnit_iff_exists_inv.mpr
    ⟨originalClosedAdjacentPairLeft K c i hi 0 (qAt K 0),
      (mul_comm _ _).trans (originalClosedAdjacentPair_inversePQ K c i hi 0)⟩
  have h := congrArg f (closedVNilAtEdge_one_ann K c i hi)
  rw [f.map_mul, f.map_zero] at h
  let x := originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K 1) i hi (residue c) (pAt K 1)
  have hread : f x = y :=
    originalClosedAdjacentPairRight_reads K c i hi 0 (pAt K 1)
  change f (originalClosedVNilGenerator K c i hi 1) * f x = 0 at h
  rw [hread] at h
  exact hy.mul_left_inj.mp (h.trans (zero_mul _).symm)

theorem closedVNil_pair_outer_right :
    originalSixFieldPairFst K c i hi (residue c) (some 3) (some 4)
      (originalClosedVNilGenerator K c i hi 3) = 0 := by
  let f := originalSixFieldPairFst K c i hi (residue c) (some 3) (some 4)
  let y := originalClosedAdjacentPairLeft K c i hi 3 (qAt K 3)
  have hy : IsUnit y := isUnit_iff_exists_inv.mpr
    ⟨originalClosedAdjacentPairRight K c i hi 3 (pAt K 4), originalClosedAdjacentPair_inversePQ K c i hi 3⟩
  have h := congrArg f (closedVNilAtEdge_three_ann K c i hi)
  rw [f.map_mul, f.map_zero] at h
  let x := originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K 3) i hi (residue c) (qAt K 3)
  have hread : f x = y :=
    originalClosedAdjacentPairLeft_reads K c i hi 3 (qAt K 3)
  change f (originalClosedVNilGenerator K c i hi 3) * f x = 0 at h
  rw [hread] at h
  exact hy.mul_left_inj.mp (h.trans (zero_mul _).symm)

#print axioms closedVNil_pair_fst_v_dvd
#print axioms closedVNil_pair_fst_far
#print axioms closedVNil_pair_fst_sixth
#print axioms closedVNil_pair_outer_left
#print axioms closedVNil_pair_outer_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
