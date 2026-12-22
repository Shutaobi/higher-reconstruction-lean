import HigherReconstruction.HAMod
import Mathlib.Algebra.Module.RingHom

/-!
# Canonical surface scalars on modules killed by the parameter
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S X Y : Type u} [CommRing R] [CommRing S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
set_option maxHeartbeats 1300000



/-- Explicit scalar morphism with principal kernel, e.g. R_c→R₀. -/
structure FibreMap (R S : Type u) [CommRing R] [CommRing S] where
  q : R →+* S
  t : R
  onto : Function.Surjective q
  ker : ∀ r, q r = 0 ↔ ∃ z, t*z=r

namespace FibreMap
variable (f : FibreMap R S) (h : ∀ x : X, f.t • x=0)

def action (X : Type u) [AddCommGroup X] [Module R X] : SMul S X :=
  ⟨fun s x => (f.onto s).choose • x⟩

include h in
theorem agrees (r : R) (x : X) :
    letI := f.action X
    f.q r • x = r • x := by
  let y := (f.onto (f.q r)).choose
  have eq : f.q (y-r) = 0 := by rw [map_sub,(f.onto _).choose_spec,sub_self]
  obtain ⟨z,hz⟩ := (f.ker _).mp eq
  change y • x = r • x
  rw [←sub_eq_zero,←sub_smul,←hz,mul_comm,mul_smul,h,smul_zero]

def scalars : Module S X :=
  letI := f.action X
  f.onto.moduleLeft f.q (f.agrees h)

include h in
theorem smul (r : R) (x : X) :
    letI := f.scalars h
    f.q r • x = r • x := f.agrees h r x

#print axioms scalars
#print axioms smul
end FibreMap

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

