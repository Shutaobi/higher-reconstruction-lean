import HigherReconstruction.D5GeoKoszulSlice
import HigherReconstruction.PeifferMatlisSocle

/-!
The preceding correction kills the socle of the Hom cokernel. We
then descend through all m-power layers, with no finite-length or
support assumption on the entire cokernel.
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

open Fibre.Through Matlis
variable (s : Slice R N P M)

def modRes : (N →ₗ[R] M) →ₗ[R] HomCoker M s.i :=
  (LinearMap.range (restrict M s.i)).mkQ

theorem modRes_onto : Function.Surjective (modRes s) :=
  (LinearMap.range (restrict M s.i)).mkQ_surjective

theorem modRes_zero (x : N →ₗ[R] M) :
    modRes s x=0 ↔ ∃ y : P →ₗ[R] M, y.comp s.i=x := by
  rw [modRes,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem annihilation (x : HomCoker M s.i) (hx : p • x=0) (hy : q • x=0) (hz : r • x=0)
    (m : Weak M [q,p]) (e : Weak (Module.End R M) [r,q,p]) : x=0 := by
  obtain ⟨a,rfl⟩ := modRes_onto s x
  rw [← map_smul, modRes_zero] at hx hy hz
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := hz
  exact (modRes_zero s a).mpr (extend s m e a u v w hu hv hw)

theorem socle {I : Ideal R} (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I)
    (m : Weak M [q,p]) (e : Weak (Module.End R M) [r,q,p])
    (x : HomCoker M s.i) (hx : Killed I x) : x=0 :=
  annihilation s x (hx p hp) (hx q hq) (hx r hr) m e

theorem powers {I : Ideal R} (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I)
    (m : Weak M [q,p]) (e : Weak (Module.End R M) [r,q,p]) (n : ℕ)
    (x : HomCoker M s.i) (hx : x ∈ layer I (HomCoker M s.i) n) : x=0 := by
  induction n generalizing x with
  | zero => exact layer_zero hx
  | succ n ih => exact socle s hp hq hr m e x (fun _ ha => ih _ (layer_succ hx ha))

end Koszul
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
