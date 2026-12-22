import HROriginalKMD5GenericCompletedEquation
import HROriginalKMD5GenericCompletedTargetQuotient
import HigherReconstruction.D5GeoNormal

/-! Exact equation ideal comparison on the completed generic ambient
coordinates. This uses the old generator H_c and two original ideal
extensions; it never replaces the singularity with a formal candidate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalD5GenericModelEquationIdeal : Ideal (Chart.Ring3 (Generic K)) :=
  Ideal.span {germ (RingHom.id (Generic K)) c}

theorem originalD5GenericCompletedEquationIdeal_map
    (e : Chart.Ring3 (Generic K) ≃+* OriginalD5AmbientGenericCompleted c)
    (hC : ∀ k : Generic K, e (MvPowerSeries.C k) = algebraMap
      (OriginalD5AmbientGenericLocal c) _ (originalD5AmbientGenericCoeff c k))
    (hP : ∀ j : Chart.Axis, e (MvPowerSeries.X j) = algebraMap
      (OriginalD5AmbientGenericLocal c) _ (originalD5AmbientGenericParameters c j)) :
    originalD5GenericModelEquationIdeal c =
      Ideal.map e.symm.toRingHom (originalD5GenericCompletedEquationIdeal c) := by
  unfold originalD5GenericCompletedEquationIdeal originalD5LocalizedEquationIdeal
  rw [Ideal.map_map, Ideal.map_map]
  change originalD5GenericModelEquationIdeal c =
    Ideal.map (e.symm.toRingHom.comp (originalD5AmbientGenericCompletionRead c))
      (Ideal.span {H_c c})
  rw [Ideal.map_span, Set.image_singleton]
  change originalD5GenericModelEquationIdeal c =
    Ideal.span {e.symm (originalD5AmbientGenericCompletionRead c (H_c c))}
  rw [originalD5AmbientGenericCompletedEquation c e hC hP]
  rfl

#print axioms originalD5GenericCompletedEquationIdeal_map
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
