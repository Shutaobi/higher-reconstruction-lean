import HigherReconstruction.IHCoinduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# The residue homomorphism as a nonzero vector in the coinduced module
-/
noncomputable section
namespace HigherReconstruction.Matlis.Hull
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000
variable {k R D : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup D] [Module R D]


attribute [local instance] action tower
variable [IsLocalRing R] (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

def point : R →ₐ[k] k :=
  let m := maximalIdeal R
  let e := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m))
    ⟨(algebraMap k (R ⧸ m)).injective,res⟩
  e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)

abbrev line : R →ₗ[k] k := (point res).toLinearMap

theorem nonzero : line res ≠ 0 := by
  intro eq
  have h := LinearMap.congr_fun eq 1
  change point res 1 = 0 at h
  rw [map_one] at h
  exact one_ne_zero h

theorem annihilated : Killed (maximalIdeal R) (line res) := by
  intro r hr
  apply LinearMap.ext
  intro x
  change point res (r*x) = 0
  have e : point res r = 0 := by
    unfold point
    dsimp only
    rw [AlgHom.comp_apply]
    have z : Ideal.Quotient.mkₐ k (maximalIdeal R) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [z,map_zero]
  rw [map_mul,e,zero_mul]

#print axioms point
#print axioms nonzero
#print axioms annihilated

end HigherReconstruction.Matlis.Hull

