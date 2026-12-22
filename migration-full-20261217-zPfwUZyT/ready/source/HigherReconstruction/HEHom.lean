import HigherReconstruction.HEExchange
import HigherReconstruction.HEFree
import HigherReconstruction.HEObstruction

/-!
# Hom base change from the actual lifting obstruction and both free-factor powers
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



open Cech.Time
variable {x y t : R} {q : N →ₗ[R] B}

theorem regular_target (u : Principal t q) (hn : Weak N [y,x,t]) :
    Cech.Time.Regular x (M →ₗ[R] B) := by
  intro a b h
  exact LinearMap.ext fun z => (u.regular hn).first (LinearMap.congr_fun h z)

theorem lift (u : Principal t q) (hn : Weak N [y,x,t])
    (hom : Weak (M →ₗ[R] N) [y,x,t]) (nx : NullPower M t x) (ny : NullPower M t y)
    (β : M →ₗ[R] B) : ∃ a : M →ₗ[R] N, ∀ m, q (a m)=β m := by
  obtain ⟨m,hx⟩ := annihilates u β nx
  obtain ⟨n,hy⟩ := annihilates u β ny
  have h : Pair x y (Mod t (M →ₗ[R] N)) := (principal _ _).regular hom
  obtain ⟨w,hw⟩ := detorsion (h.powers m n) (increase (regular_target u hn) m)
    (inject u (regular_head hn)) β hx hy
  obtain ⟨a,rfl⟩ := onto t _ w
  exact ⟨a,LinearMap.congr_fun hw⟩

/-- Exact lifting under the original order x,y,t, with the target
and the Hom module checked separately. -/
theorem lift_original [IsLocalRing R] [IsNoetherianRing R]
    [Module.Finite R N] [Module.Finite R (M →ₗ[R] N)]
    (u : Principal t q) (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hn : Weak N [t,y,x]) (hom : Weak (M →ₗ[R] N) [t,y,x])
    (nx : NullPower M t x) (ny : NullPower M t y)
    (β : M →ₗ[R] B) : ∃ a : M →ₗ[R] N, ∀ m, q (a m)=β m :=
  lift u (time_first hx hy hn) (time_first hx hy hom) nx ny β

#print axioms lift
#print axioms lift_original

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

