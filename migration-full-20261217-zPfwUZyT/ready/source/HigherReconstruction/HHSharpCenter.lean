import HigherReconstruction.HHSharpComplete

/-! # The central complete-local hypotheses with the canonical residue map. -/
noncomputable section
namespace HigherReconstruction.HHSharp
universe u
variable (k : Type u) [Field k]

def Central (Z : Type u) [CommRing Z] [Algebra k Z] [IsLocalRing Z] : Prop :=
  Module.Finite Z Z ∧ IsNoetherianRing Z ∧
  IsAdicComplete (IsLocalRing.maximalIdeal Z) Z ∧
  Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z))

theorem field_central : Central k k := by
  unfold Central
  rw [IsLocalRing.maximalIdeal_eq_bot]
  exact ⟨inferInstance,inferInstance,inferInstance,Ideal.Quotient.mk_surjective⟩

namespace Laurent

attribute [local instance] local_ring

theorem actual_residue :
    Function.Surjective (algebraMap k (O k ⧸ maximal k)) := by
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨residue k x,?_⟩
  rw [← Ideal.Quotient.mk_algebraMap]
  apply Ideal.Quotient.eq.mpr
  rw [maximal_iff,map_sub,(residue k).commutes]
  exact sub_self _

theorem central : Central k (O k) :=
  ⟨inferInstance,noetherian k,complete k,actual_residue k⟩

end Laurent
end HigherReconstruction.HHSharp
