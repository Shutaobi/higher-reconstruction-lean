import HigherReconstruction.GMSummand
import HigherReconstruction.HEHom

/-!
# Depth of the actual endomorphism summand
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



variable {L : Type u} [AddCommGroup L] [Module R L]

def includeEnd (i : M →ₗ[R] L) (p : L →ₗ[R] M) :
    Module.End R M →ₗ[R] Module.End R L where
  toFun a := i.comp (a.comp p)
  map_add' a b := LinearMap.ext fun x => map_add i (a (p x)) (b (p x))
  map_smul' r a := LinearMap.ext fun x => map_smul i r (a (p x))

theorem end_depth (i : M →ₗ[R] L) (p : L →ₗ[R] M) (e : p.comp i=LinearMap.id)
    {l : List R} (h : Weak (Module.End R L) l) : Weak (Module.End R M) l := by
  refine Depth.Trace.retract (includeEnd i p) (includeEnd p i) ?_ l h
  have r (x : M) : p (i x) = x := LinearMap.congr_fun e x
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change p (i (f (p (i x)))) = f x
  rw [r,r]

theorem snd_depth {l : List R} (h : Weak (Module.End R (R × M)) l) :
    Weak (Module.End R M) l :=
  end_depth (LinearMap.inr R R M) (LinearMap.snd R R M) rfl h

#print axioms includeEnd
#print axioms snd_depth

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

