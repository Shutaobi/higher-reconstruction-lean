import HigherReconstruction.HHFiniteDual
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple right modules give simple left duals

This file does not posit a bijection of simple objects. It builds the
left action on the k-dual, identifies that action with the dual right
action over Rᵐᵒᵖ, and proves simplicity by annihilators. The proof uses
finite-dimensionality over k, with no finiteness condition on R itself.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open HHBarMap MulOpposite
noncomputable section
variable {k R S : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S]

def dualLeft (U : RightAct k R S) : Module R (DualOf k S) where
  smul a ξ := (dualAct U).act (op a) ξ
  one_smul ξ := by
    change (dualAct U).act (op 1) ξ = ξ
    rw [op_one, (dualAct U).one]
  mul_smul a b ξ := by
    change (dualAct U).act (op (a*b)) ξ =
      (dualAct U).act (op a) ((dualAct U).act (op b) ξ)
    rw [op_mul, (dualAct U).mul]
  smul_add a ξ η := map_add ((dualAct U).act (op a)) ξ η
  smul_zero a := map_zero ((dualAct U).act (op a))
  add_smul a b ξ := by
    change (dualAct U).act (op (a+b)) ξ = _
    rw [op_add, map_add]
    rfl
  zero_smul ξ := by
    change (dualAct U).act (op 0) ξ = _
    rw [op_zero, map_zero]
    rfl

theorem dualLeft_eval (U : RightAct k R S) (a : R) (ξ : DualOf k S) (s : S) :
    letI := dualLeft U
    (a • ξ) s = ξ (U.act a s) := rfl

theorem dualLeft_tower (U : RightAct k R S) :
    letI := dualLeft U
    IsScalarTower k R (DualOf k S) := by
  letI := dualLeft U
  constructor
  intro c a ξ
  apply LinearMap.ext
  intro s
  change ξ (U.act (c • a) s) = c • ξ (U.act a s)
  rw [map_smul, LinearMap.smul_apply, map_smul]

/-- A proper subspace of the finite dual misses an evaluation functional. -/
theorem separates_not_mem [FiniteDimensional k S] (P : Submodule k (DualOf k S))
    (ξ : DualOf k S) (h : ξ ∉ P) : ∃ x, (∀ η ∈ P, η x = 0) ∧ ξ x ≠ 0 := by
  have hn : P.mkQ ξ ≠ 0 := fun e => h ((Submodule.Quotient.mk_eq_zero P).mp e)
  have hl : ∃ L : DualOf k (DualOf k S ⧸ P), L (P.mkQ ξ) ≠ L 0 := by
    by_contra! H
    exact hn (dual_separates (k:=k) _ _ H)
  obtain ⟨L,hL⟩ := hl
  obtain ⟨x,ex⟩ := eval_surjective (L.comp P.mkQ)
  have e (η : DualOf k S) : η x = L (P.mkQ η) := LinearMap.congr_fun ex η
  refine ⟨x, ?_, ?_⟩
  · intro η hη
    have zero : P.mkQ η = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hη
    rw [e,zero,map_zero]
  · rw [e]
    rwa [map_zero] at hL

theorem finite_dual (k S : Type*) [Field k] [AddCommGroup S] [Module k S]
    [FiniteDimensional k S] : FiniteDimensional k (DualOf k S) := by
  let B := Module.finBasis k S
  let F : (DualOf k S) →ₗ[k] (Fin (Module.finrank k S) → k) :=
    LinearMap.pi fun i => (evalL k S) (B i)
  apply Module.Finite.of_injective F
  intro f g e
  apply B.ext
  intro i
  exact congrFun e i

/-- The right module S is over Rᵐᵒᵖ; its dual is an honest left R-module. -/
theorem simple_dual (k R S : Type*) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [FiniteDimensional k S] [IsSimpleModule Rᵐᵒᵖ S] :
    letI := dualLeft (rightAct k R S)
    IsSimpleModule R (DualOf k S) := by
  let U := rightAct k R S
  letI := dualLeft U
  letI := dualLeft_tower U
  letI := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  obtain ⟨x,hx⟩ := exists_ne (0:S)
  have hex : ∃ φ : DualOf k S, φ ≠ 0 := by
    by_contra! he
    apply hx
    apply dual_separates (k:=k)
    intro φ
    rw [he φ]
    rfl
  obtain ⟨φ,hφ⟩ := hex
  letI : Nontrivial (DualOf k S) := ⟨φ,0,hφ⟩
  apply (isSimpleModule_iff R (DualOf k S)).mpr
  apply IsSimpleOrder.of_forall_eq_top
  intro P hp
  let K : Submodule Rᵐᵒᵖ S := {
    carrier := {x | ∀ ξ ∈ P, ξ x = 0}
    zero_mem' := fun ξ _ => map_zero ξ
    add_mem' := by
      intro x y hx hy ξ hξ
      rw [map_add,hx ξ hξ,hy ξ hξ,add_zero]
    smul_mem' := by
      intro r x hx ξ hξ
      exact hx (unop r • ξ) (P.smul_mem _ hξ) }
  have kb : K = ⊥ := by
    apply (eq_bot_or_eq_top K).resolve_right
    intro all
    apply hp
    apply bot_unique
    intro ξ hξ
    change ξ = 0
    apply LinearMap.ext
    intro s
    have hs : s ∈ K := all.symm ▸ Submodule.mem_top
    exact hs ξ hξ
  apply top_unique
  intro ξ _
  by_contra h
  obtain ⟨s,hs,ne⟩ := separates_not_mem (P.restrictScalars k) ξ h
  have hsk : s ∈ K := hs
  rw [kb,Submodule.mem_bot] at hsk
  exact ne (hsk ▸ map_zero ξ)

end
end HigherReconstruction.HHArityCone.Opposite
