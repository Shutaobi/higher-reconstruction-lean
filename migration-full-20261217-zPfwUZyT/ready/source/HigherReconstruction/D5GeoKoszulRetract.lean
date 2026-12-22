import HigherReconstruction.D5GeoKoszulParameters
import HigherReconstruction.GMSummand

/-!
The corner End(M) is a genuine R-linear retract of End(R ⊕ M).
No freeness, flatness, or regularity is transferred by an arbitrary
vector-space identification.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace Koszul
open FiniteQuotient.Recognition.Periodic
open Depth
universe u
variable {R M P N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    {p q r : R}
set_option maxHeartbeats 300000

def corner (u : M →ₗ[R] P) (v : P →ₗ[R] M) : Module.End R M →ₗ[R] Module.End R P where
  toFun a := u.comp (a.comp v)
  map_add' _ _ := by rw [LinearMap.add_comp,LinearMap.comp_add]
  map_smul' _ _ := by rw [LinearMap.smul_comp,LinearMap.comp_smul,RingHom.id_apply]

theorem corner_reg (u : M →ₗ[R] P) (v : P →ₗ[R] M) (h : v.comp u = LinearMap.id)
    (l : List R) (reg : Weak (Module.End R P) l) : Weak (Module.End R M) l := by
  apply Trace.retract (corner u v) (corner v u) _ l reg
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change v (u (a (v (u x)))) = a x
  have e (z : M) : v (u z)=z := LinearMap.congr_fun h z
  rw [e,e]

theorem end_reg (l : List R) (reg : Weak (Module.End R (R × M)) l) :
    Weak (Module.End R M) l :=
  corner_reg (LinearMap.inr R R M) (LinearMap.snd R R M) rfl l reg

end Koszul
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
