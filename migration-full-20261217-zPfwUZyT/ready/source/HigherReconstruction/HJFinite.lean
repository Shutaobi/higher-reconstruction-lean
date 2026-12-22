import HigherReconstruction.HJList

/-!
# Finite products of finite modules without extra imports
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



theorem finite_pair [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R (M × N) := by
  have a := (Module.Finite.fg_top (R:=R) (M:=M)).map (LinearMap.inl R M N)
  have b := (Module.Finite.fg_top (R:=R) (M:=N)).map (LinearMap.inr R M N)
  have e : Submodule.map (LinearMap.inl R M N) ⊤ ⊔ Submodule.map (LinearMap.inr R M N) ⊤ = ⊤ := by
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_map.mpr ⟨x.1,Submodule.mem_top,rfl⟩,
        _,Submodule.mem_map.mpr ⟨x.2,Submodule.mem_top,rfl⟩,by simp⟩
  exact ⟨e ▸ a.sup b⟩
#print axioms finite_pair

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

