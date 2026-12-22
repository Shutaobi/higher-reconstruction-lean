import HigherReconstruction.GRCarry

/-!
# Transport of ordinary unital dg algebra structures along a graded conjugation
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')
open Ordinary
namespace Carry
variable {V Z : Type u} [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
    (E : V ≃ₗ[k] Z) (G : Grading k V)

variable {G} (R : Ambient G)
    (h : DirectSum.IsInternal (part (grading E G)))

def ambient : Ambient (grading E G) where
  direct := h
  negative := by
    intro i z hi hz
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [R.negative hi ((mem _ _ _ _).mp hz),map_zero]
  unit := E R.unit
  one_mem := (mem _ _ _ _).mpr R.one_mem
  mul := mul E R
  left := by
    intro z
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [mul_apply,R.left]
  right := by
    intro z
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [mul_apply,R.right]
  assoc := by
    intro x y z
    obtain ⟨x,rfl⟩ := E.surjective x
    obtain ⟨y,rfl⟩ := E.surjective y
    obtain ⟨z,rfl⟩ := E.surjective z
    simp only [mul_apply,R.assoc]
  weight := by
    intro i j x y hx hy
    obtain ⟨x,rfl⟩ := E.surjective x
    obtain ⟨y,rfl⟩ := E.surjective y
    rw [mul_apply,mem]
    exact R.weight ((mem _ _ _ _).mp hx) ((mem _ _ _ _).mp hy)
  deriv := by
    intro i x hx y
    obtain ⟨x,rfl⟩ := E.surjective x
    obtain ⟨y,rfl⟩ := E.surjective y
    change conjugate E G.d _ = mul E R (conjugate E G.d _) _ +
      _ • mul E R _ (conjugate E G.d _)
    rw [mul_apply,conjugate_apply,conjugate_apply,conjugate_apply,mul_apply,mul_apply,
      R.deriv ((mem _ _ _ _).mp hx),map_add,map_smul]

def arrow : DG.Arrow R.dg (ambient E R h).dg :=
  R.ordinaryArrow (ambient E R h) (map E G) rfl
    (fun x y => (mul_apply E R x y).symm) (quasi E G)

#print axioms ambient
#print axioms arrow
end Carry
end HigherReconstruction.PCDual.GZ
