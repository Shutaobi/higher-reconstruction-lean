import HigherReconstruction.HOPair
import HigherReconstruction.HJClass

/-!
# If all labels were fixed, every MCM module would be stably self-syzygetic
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000



theorem term_self (h : Action R A 1) (i : V) : SyzygyFixed R (A i) := by
  obtain ⟨L,F,_,_,_,_,_,_,⟨a⟩,d⟩ := (h i [i]).mpr rfl
  obtain ⟨z⟩ := one_pair d rfl
  exact ⟨L,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨a⟩,⟨z.symm⟩⟩

theorem self_of_form (h : Action R A 1) {l : List V}
    (d : Form R A M l) : SyzygyFixed R M := by
  induction d with
  | free M => exact free_self
  | term i => exact term_self h i
  | prod _ _ a b => exact sum_self a b
  | via e _ a => exact move_self e a

open IsLocalRing
theorem all_self [IsLocalRing R] [Module.Finite R M] (a : Classification R A)
    (h : Action R A 1) {x y : R} (p : Depth.Weak M [y,x])
    (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R) :
    SyzygyFixed R M := by
  rcases subsingleton_or_nontrivial M with t|t
  · letI := Module.Free.of_subsingleton R M
    exact free_self
  · have hm : ∀ z ∈ [y,x], z ∈ maximalIdeal R := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact hy
      · exact hx
    obtain ⟨l,d⟩ := a.decompose M ⟨[y,x],rfl,hm,Depth.Trace.regular_of_weak hm p⟩
    exact self_of_form h d

#print axioms term_self
#print axioms self_of_form
#print axioms all_self

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

