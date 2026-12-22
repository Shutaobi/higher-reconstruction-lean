import HigherReconstruction.GZTheorem

/-!
# Conjugating the ambient differential and the ordinary arrow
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

def conjugate (d : Module.End k V) : Module.End k Z :=
  E.toLinearMap.comp (d.comp E.symm.toLinearMap)

theorem conjugate_apply (d : Module.End k V) (x : V) :
    conjugate E d (E x) = E (d x) := by
  change E (d (E.symm (E x))) = _
  rw [E.symm_apply_apply]

def grading : Grading k Z where
  C n := (G.C n).map E.toLinearMap
  d := conjugate E G.d
  sq := by
    intro x
    obtain ⟨x,rfl⟩ := E.surjective x
    rw [conjugate_apply,conjugate_apply,G.sq,map_zero]
  shift := by
    rintro n _ ⟨x,hx,rfl⟩
    exact ⟨_,G.shift hx,(conjugate_apply E G.d x).symm⟩

theorem mem (x : V) (n : ℤ) : E x ∈ (grading E G).C n ↔ x ∈ G.C n := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact E.injective h ▸ hy
  · exact fun hx => ⟨_,hx,rfl⟩

def map : Chain G (grading E G) where
  f := E.toLinearMap
  graded := fun h => (mem E G _ _).mpr h
  comm := fun x => (conjugate_apply E G.d x).symm

theorem quasi : QuasiIso (map E G) := by
  apply ConeExact.quasiIso
  rintro n x _ _ ⟨y,hy,rfl⟩ _ he
  exact ⟨y,0,hy,((grading E G).C _).zero_mem,
    E.injective (he.symm.trans (conjugate_apply E G.d y)),
    by rw [map_zero,add_zero];rfl⟩

variable {G} (R : Ambient G)

def mul : Z →ₗ[k] Z →ₗ[k] Z :=
  LinearMap.mk₂ k (fun x y => E (R.mul (E.symm x) (E.symm y)))
    (by intro x y z;simp only [map_add,LinearMap.add_apply])
    (by intro a x y;simp only [map_smul,LinearMap.smul_apply])
    (by intro x y z;simp only [map_add])
    (by intro a x y;simp only [map_smul])

theorem mul_apply (x y : V) : mul E R (E x) (E y) = E (R.mul x y) := by
  change E (R.mul (E.symm (E x)) (E.symm (E y))) = _
  rw [E.symm_apply_apply,E.symm_apply_apply]

#print axioms grading
#print axioms quasi
#print axioms mul_apply
end Carry
end HigherReconstruction.PCDual.GZ
