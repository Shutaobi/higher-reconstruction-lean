import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Select actual members of a spanning family, with *the same index*
as a reference basis on the actual fiber. Equality of finite
dimensions determines the relabeling; no selected vector is replaced. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualSpanningFamily_select_on_reference_index
    {K M I J : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype I]
    (ref : Module.Basis I K M) (v : J → M) (gen : Submodule.span K (Set.range v) = ⊤) :
    ∃ (s : I → J) (b : Module.Basis I K M), Function.Injective s ∧ ∀ i, b i = v (s i) := by
  classical
  letI : Module.Finite K M := Module.Finite.of_basis ref
  obtain ⟨ι, a, ha, span, independent⟩ := exists_linearIndependent' K v
  letI : Finite ι := independent.finite
  letI : Fintype ι := Fintype.ofFinite ι
  have full : Submodule.span K (Set.range (v ∘ a)) = ⊤ := span.trans gen
  let raw := Module.Basis.mk independent (top_le_iff.mpr full)
  have card : Fintype.card ι = Fintype.card I :=
    (Module.finrank_eq_card_basis raw).symm.trans (Module.finrank_eq_card_basis ref)
  let e : ι ≃ I := Fintype.equivOfCardEq card
  refine ⟨a ∘ e.symm, raw.reindex e, ha.comp e.symm.injective, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.mk_apply _ _ _

#print axioms actualSpanningFamily_select_on_reference_index
end HigherReconstruction.D5ActualAffine
end
