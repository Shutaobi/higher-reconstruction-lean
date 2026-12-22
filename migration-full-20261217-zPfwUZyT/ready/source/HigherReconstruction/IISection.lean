import HigherReconstruction.GMSummand
import HigherReconstruction.PeifferTranspose
import Mathlib.Algebra.Module.Equiv.Opposite

/-!
# The generator is a direct summand of its endomorphism ring; transport the same regular sequence
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing Module
open scoped Classical
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 45000
variable {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {m n : ℕ} 


namespace Depth

theorem along_split [IsLocalRing R] [Module.Finite R N] [Nontrivial N] {d : ℕ}
    (i : N →ₗ[R] M) (p : M →ₗ[R] N) (e : p.comp i = LinearMap.id)
    (depth : AtLeast R M d) : AtLeast R N d := by
  obtain ⟨l,n,h,r⟩ := depth
  exact ⟨l,n,h,Trace.regular_of_weak h (Trace.retract i p e l r.1)⟩

theorem along [IsLocalRing R] [Module.Finite R M] [Nontrivial M] {d : ℕ}
    (e : M ≃ₗ[R] N) (depth : AtLeast R M d) : AtLeast R N d := by
  letI : Module.Finite R N := Module.Finite.of_surjective e.toLinearMap e.surjective
  haveI : Nontrivial N := e.symm.surjective.nontrivial
  exact along_split e.symm.toLinearMap e.toLinearMap (LinearMap.ext e.apply_symm_apply) depth

variable (R M)

def insert : (R × M) →ₗ[R] End R (R × M) where
  toFun x := (LinearMap.fst R R M).smulRight x
  map_add' x y := LinearMap.ext fun z => smul_add z.1 x y
  map_smul' a x := LinearMap.ext fun z => smul_comm z.1 a x

theorem split_end : (LinearMap.applyₗ (R:=R) (M:=R × M) (M₂:=R × M) (1,0)).comp (insert R M) =
    LinearMap.id := LinearMap.ext fun x => one_smul R x

variable {R M}

theorem generator [IsLocalRing R] [Module.Finite R (R × M)] {d : ℕ}
    (depth : AtLeast R (End R (R × M)) d) : AtLeast R (R × M) d :=
  along_split _ _ (split_end R M) depth

theorem transpose [IsLocalRing R] [Module.Finite R (End R M)] [Nontrivial M] [IsReflexive R M] {d : ℕ}
    (depth : AtLeast R (End R M) d) : AtLeast R (End R (Dual R M)) d :=
  along ((MulOpposite.opLinearEquiv R).trans (DualEnd.opposite R M).toLinearEquiv) depth

#print axioms along_split
#print axioms along
#print axioms split_end
#print axioms generator
#print axioms transpose
end Depth

end HigherReconstruction.FiniteQuotient.Recognition.Periodic

