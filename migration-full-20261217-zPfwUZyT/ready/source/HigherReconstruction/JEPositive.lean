import HigherReconstruction.D5GeoCechPositive
import HigherReconstruction.D5GeoSerre

/-!
# §7.4 from vanishing canonically to cocycle lifting for the actual structure sheaf
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

namespace Sections
open D5Contact.Formal.Geometry.Cech

variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]

/-- In the direction needed here vanishing is not enough without the
square-zero identity, because the denominator of Coh is an intersection. -/
theorem lift_cycle {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}
    (d : ∀ x, g (f x) = 0) (v : Subsingleton (Coh f g)) : Function.Exact f g := by
  intro y
  constructor
  · intro h
    let t : LinearMap.ker g := ⟨y,h⟩
    have hz : (Submodule.Quotient.mk t : Coh f g) = 0 := v.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  · rintro ⟨x,rfl⟩
    exact d x

variable {X' Y' Z' : Type u} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
  [Module R X'] [Module R Y'] [Module R Z']

/-- Crepant trivialization commutes with restriction. Only cochains
over the canonical bundle carry the external vanishing hypothesis. -/
theorem trivialize (a : X ≃ₗ[R] X') (b : Y ≃ₗ[R] Y') (c : Z ≃ₗ[R] Z')
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} {u : X' →ₗ[R] Y'} {v : Y' →ₗ[R] Z'}
    (p : ∀ x, b (f x) = u (a x)) (q : ∀ y, c (g y) = v (b y))
    (d : ∀ x, g (f x) = 0) (h : Subsingleton (Coh f g)) : Function.Exact u v := by
  have s : transport a b f = u := by
    ext x
    change b (f (a.symm x)) = u x
    rw [p,a.apply_symm_apply]
  have t : transport b c g = v := by
    ext y
    change c (g (b.symm y)) = v y
    rw [q,b.apply_symm_apply]
  rw [←s,←t]
  exact transport_pair a b c (lift_cycle d h)

#print axioms lift_cycle
#print axioms trivialize
end Sections
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

