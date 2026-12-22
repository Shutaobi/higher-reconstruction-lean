import Mathlib.LinearAlgebra.Dual.Defs
import HigherReconstruction.FEMove
import HigherReconstruction.FDStrict
import HigherReconstruction.FDFree

/-!
# The dual of every module is regular on the first two parameters
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



variable {x y : R}

theorem member (m : M) :
    m ∈ part [x] M ↔ ∃ n : M, x • n = m := by
  rw [cons]
  constructor
  · rintro ⟨w,hw,v,hv⟩
    rw [nil] at hw
    rw [hw,zero_add] at hv
    exact ⟨v,hv⟩
  · rintro ⟨v,rfl⟩
    exact ⟨0,(nil _).mpr rfl,v,zero_add _⟩

theorem dual_pair (reg : Weak R [y,x]) : Weak (Module.Dual R M) [y,x] := by
  rw [Weak,Weak] at reg ⊢
  have cancel : Function.Injective (x * ·) := by
    intro u v e
    apply sub_eq_zero.mp
    rw [←nil (S:=R)]
    apply reg.1.2
    dsimp only at e
    rw [nil,smul_eq_mul,mul_sub,e,sub_self]
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro f hf
    rw [nil] at hf ⊢
    apply LinearMap.ext
    intro t
    exact cancel ((LinearMap.congr_fun hf t).trans (mul_zero _).symm)
  · intro f hf
    obtain ⟨g,hg⟩ := (member _).mp hf
    have div (t : M) : ∃ r : R, x • r = f t :=
      (member _).mp (reg.2 (f t) ((member _).mpr ⟨g t,LinearMap.congr_fun hg t⟩))
    choose k hk using div
    simp only [smul_eq_mul] at hk
    let d : Module.Dual R M := {
      toFun := k
      map_add' := fun a b => cancel (by dsimp only; rw [mul_add,hk,hk,hk,map_add])
      map_smul' := fun a b => cancel (by dsimp only; rw [hk,map_smul,smul_eq_mul,RingHom.id_apply,
        smul_eq_mul,mul_left_comm x a,hk]) }
    exact (member _).mpr ⟨d,LinearMap.ext hk⟩

#print axioms dual_pair

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

