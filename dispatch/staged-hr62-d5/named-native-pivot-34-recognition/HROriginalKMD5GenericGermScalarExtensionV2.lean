import HROriginalKMD5GenericCompletedEquation
import HigherReconstruction.D5GeoNormal

/-! The actual completed equation is functorial under extension of
the very same coefficient field. Check constants and all three
centered parameters in the original ambient read. The separately
verified normal form can then be compared on the literal equation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular Chart
open MvPowerSeries (C X)
universe u v
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L]
variable (σ : Generic K →+* L) (c : K)

theorem originalD5GenericGerm_map
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u}) :
    MvPowerSeries.map σ (germ (RingHom.id (Generic K)) c) = germ σ c := by
  obtain ⟨e, hc, hp⟩ := originalD5AmbientGenericCompletedMarkedEquiv c disk completedRegular
  let m : Ring3 (Generic K) →+* Ring3 L := MvPowerSeries.map σ
  let read : S K →+* Ring3 (Generic K) :=
    e.symm.toRingHom.comp (originalD5AmbientGenericCompletionRead c)
  let f : S K →+* Ring3 L := m.comp read
  have hparam (j : Axis) : e.symm (algebraMap (OriginalD5AmbientGenericLocal c)
      (OriginalD5AmbientGenericCompleted c) (originalD5AmbientGenericParameters c j)) = X j :=
    (congrArg e.symm (hp j).symm).trans (e.symm_apply_apply _)
  have hparam' (j : Axis) : m (e.symm (algebraMap (OriginalD5AmbientGenericLocal c)
      (OriginalD5AmbientGenericCompleted c) (originalD5AmbientGenericParameters c j))) = X j := by
    rw [hparam]
    exact MvPowerSeries.map_X σ j
  have haxis (a : Base K) : read (Section.axis a) = C (algebraMap (Base K) (Generic K) a) := by
    change e.symm (originalD5AmbientGenericCompletionRead c (Section.axis a)) = _
    apply e.injective
    rw [e.apply_symm_apply, hc]
    exact congrArg (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c))
      (originalD5AmbientGenericCoeff_read c a).symm
  have haxis' (a : Base K) : f (Section.axis a) =
      C (σ (algebraMap (Base K) (Generic K) a)) := by
    change m (read (Section.axis a)) = _
    rw [haxis]
    exact MvPowerSeries.map_C σ _
  rw [← originalD5AmbientGenericCompletedEquation c e hc hp]
  change f (H_c c) = germ σ c
  exact originalD5TranslatedGerm_eq_from_centeredReads σ c f haxis'
    (hparam' Axis.x) (hparam' Axis.u) (hparam' Axis.z)

theorem originalD5GenericGerm_constantCoeff :
    MvPowerSeries.constantCoeff (germ σ c) = 0 := by
  have h := congrArg (MvPowerSeries.constantCoeff (σ := Axis) (R := L)) (germ_square σ c)
  simp only [map_mul, map_add, map_pow, MvPowerSeries.constantCoeff_X,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at h
  have hY : MvPowerSeries.constantCoeff (Chart.embed (Y σ c)) = σ (A c) := by
    simp only [Y, map_add, Chart.embed_C, Chart.embed_X, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_X, add_zero]
  rw [hY] at h
  exact (mul_eq_zero.mp h).resolve_left (center_ne σ c)

#print axioms originalD5GenericGerm_map
#print axioms originalD5GenericGerm_constantCoeff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
