import HigherReconstruction.IBHom
import HigherReconstruction.IAColumns

/-!
# Matrices over the opposite endomorphism ring are exactly postcomposition on represented columns
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 32000
variable {R : Type u} [CommRing R] {U X Y : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
attribute [local instance] right_action
local notation "D" => (Module.End R U)ᵐᵒᵖ


variable {n m : ℕ}
variable (f : (Fin n → (Module.End R U)ᵐᵒᵖ) →ₗ[(Module.End R U)ᵐᵒᵖ] (Fin m → (Module.End R U)ᵐᵒᵖ))


def rep (α : (Fin n → D) →ₗ[D] (Fin m → D)) : (Fin n → U) →ₗ[R] (Fin m → U) :=
  ∑ i : Fin n, ((matrix (R:=R) (U:=U) (ι:=Fin m)).symm (α (Pi.single i 1))).comp (LinearMap.proj (R:=R) (φ:=fun _ : Fin n => U) i)


theorem rep_comm (v : Fin n → D) :
    post (U:=U) (rep (R:=R) (U:=U) (n:=n) (m:=m) f) ((matrix (R:=R) (U:=U) (ι:=Fin n)).symm v) = (matrix (R:=R) (U:=U) (ι:=Fin m)).symm (f v) := by
  let g : (Fin n → D) →ₗ[D] (U →ₗ[R] (Fin m → U)) := (matrix (R:=R) (U:=U) (ι:=Fin m)).symm.toLinearMap.comp f
  have e := congrArg g (basis_sum v)
  rw [map_sum] at e
  simp only [map_smul] at e
  change post (U:=U) (rep (R:=R) (U:=U) (n:=n) (m:=m) f) ((matrix (R:=R) (U:=U) (ι:=Fin n)).symm v) = g v
  rw [←e]
  apply LinearMap.ext
  intro x
  change rep (R:=R) (U:=U) (n:=n) (m:=m) f (((matrix (R:=R) (U:=U) (ι:=Fin n)).symm v) x) = _
  rw [rep,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem rep_ker (a : U →ₗ[R] (Fin n → U)) :
    f ((matrix (R:=R) (U:=U) (ι:=Fin n)) a) = 0 ↔ ∀ x, rep (R:=R) (U:=U) (n:=n) (m:=m) f (a x) = 0 := by
  have h := rep_comm f ((matrix (R:=R) (U:=U) (ι:=Fin n)) a)
  rw [(matrix (R:=R) (U:=U) (ι:=Fin n)).symm_apply_apply] at h
  constructor
  · intro z x
    rw [z,map_zero] at h
    exact LinearMap.congr_fun h x
  · intro z
    have k : post (U:=U) (rep (R:=R) (U:=U) (n:=n) (m:=m) f) a = 0 := LinearMap.ext z
    apply (matrix (R:=R) (U:=U) (ι:=Fin m)).symm.injective
    rw [map_zero,←h,k]

#print axioms rep_comm
#print axioms rep_ker

end HigherReconstruction.FiniteQuotient.Central

