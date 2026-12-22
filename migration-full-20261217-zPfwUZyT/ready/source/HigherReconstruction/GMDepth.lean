import HigherReconstruction.GMFinite
import HigherReconstruction.GMExt
import HigherReconstruction.GMFirst
import HigherReconstruction.GMSummand

/-!
# The exact depth-three consequence of the dual cokernel
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



variable {x y z : R} {n : ℕ}

/-- Coker(Hom(F,R) → Hom(N,R)) = 0 gives a genuine third syzygy
for the trace self-dual M, hence the stated three regular elements. -/
theorem through_three (e : Slice R N (Fin n → R) M) (self : M ≃ₗ[R] Module.Dual R M)
    (h : Subsingleton (obstruction e)) (reg : Weak R [z,y,x]) : Weak M [z,y,x] := by
  have pair : Weak R [y,x] := by rw [Weak] at reg;exact reg.1
  have result := step (dual e h) z [y,x] (dual_pair pair) (dual_free [z,y,x] reg)
  exact retract self.toLinearMap self.symm.toLinearMap
    (LinearMap.ext fun _ => self.symm_apply_apply _) _ result

theorem positive_depth [IsNoetherianRing R] [Module.Finite R M]
    (self : M ≃ₗ[R] Module.Dual R M)
    (van : Subsingleton (positive R 0 M))
    (reg : Weak R [z,y,x]) : Weak M [z,y,x] := by
  rw [positive] at van
  exact through_three (presentation R M) self van reg

/-- The displayed regular sequence itself works on every finite nonzero
direct summand; depth ≥ 3 is not a substitute for a weak higher Ext
hypothesis. -/
theorem on_retract [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] [Nontrivial N]
    (self : M ≃ₗ[R] Module.Dual R M) (van : Subsingleton (positive R 0 M))
    (reg : Weak R [z,y,x]) (max : ∀ u ∈ [z,y,x], u ∈ maximalIdeal R)
    (i : N →ₗ[R] M) (p : M →ₗ[R] N) (split : p.comp i = LinearMap.id) :
    Regular N [z,y,x] ∧ AtLeast R N 3 := by
  letI : Module.Finite R N := Module.Finite.of_surjective p
    (fun a => ⟨i a,LinearMap.congr_fun split a⟩)
  have a := regular_of_weak max (retract i p split _ (positive_depth self van reg))
  exact ⟨a,[z,y,x],rfl,max,a⟩

#print axioms through_three
#print axioms positive_depth
#print axioms on_retract

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

