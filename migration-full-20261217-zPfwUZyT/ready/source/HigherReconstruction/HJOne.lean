import HigherReconstruction.HJEmpty

/-!
# A singleton ordinary label yields a concrete stable inverse pair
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



theorem one_pair {l : List V} (d : Form R A M l) {i : V} (h : l=[i]) :
    Nonempty (StablePair R M (A i)) := by
  induction d with
  | free M => cases h
  | term j =>
    obtain rfl := (List.cons.inj h).1
    exact ⟨StablePair.ofEquiv (LinearEquiv.refl R _)⟩
  | @prod M N _ _ _ _ l r a b u v =>
    rcases append_one h with ⟨hl,hr⟩|⟨hl,hr⟩
    · obtain ⟨_,_⟩ := empty_free a hl
      obtain ⟨z⟩ := v hr
      let f := StablePair.ofEquiv (LinearEquiv.prodComm R M N)
      exact ⟨(f.trans (dropFree R N M)).trans z⟩
    · obtain ⟨_,_⟩ := empty_free b hr
      obtain ⟨z⟩ := u hl
      exact ⟨(dropFree R M N).trans z⟩
  | via e _ a =>
    obtain ⟨z⟩ := a h
    exact ⟨(StablePair.ofEquiv e.symm).trans z⟩

#print axioms one_pair

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

