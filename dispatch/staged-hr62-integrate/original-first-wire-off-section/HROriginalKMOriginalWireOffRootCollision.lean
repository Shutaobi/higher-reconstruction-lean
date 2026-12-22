import HROriginalKMOriginalWireOffRootFactors
import HROriginalKMOriginalWireOffArcReads
import HROriginalKMOriginalWireOffSupport

/-! Distinct marked roots on the literal affine arc can meet in a
prime only when the t² factor vanishes. At such an actual prime
all five root readings vanish. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffRootCollision
open Weyl HROriginalWireOffRootFactors HROriginalWireOffArcReads HROriginalWireOffSupport
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem affineRootCollision_all_roots (c : K) (P : PrimeSpectrum (Surface c))
    (j k : Fin 5) (hjk : j ≠ k) (h : arcWireRoot c j - arcWireRoot c k ∈ P.asIdeal) :
    ∀ l : Fin 5, arcWireRoot c l ∈ P.asIdeal := by
  let t := arcWireDisk c (PowerSeries.X ^ 2)
  let u := fun l : Fin 5 => arcWireDisk c (actualDiskCore c l)
  have hroot (l : Fin 5) : arcWireRoot c l = t * u l := by
    change arcWireDisk c (diskArc c l) = arcWireDisk c (PowerSeries.X ^ 2) * arcWireDisk c (actualDiskCore c l)
    rw [← map_mul, ← actualDiskRoot_factor]
  have hv : IsUnit (u j - u k) := by
    change IsUnit (arcWireDisk c (actualDiskCore c j) - arcWireDisk c (actualDiskCore c k))
    rw [← map_sub]
    exact (actualDiskCore_difference_unit c j k hjk).map (arcWireDisk c)
  rw [hroot j, hroot k, ← mul_sub] at h
  have ht : t ∈ P.asIdeal := (P.isPrime.mem_or_mem h).resolve_right (prime_avoids_unit P hv)
  intro l
  rw [hroot]
  exact P.asIdeal.mul_mem_right _ ht

#print axioms affineRootCollision_all_roots
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffRootCollision
