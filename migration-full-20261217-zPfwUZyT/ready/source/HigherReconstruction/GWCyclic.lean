import HigherReconstruction.GWTower

/-!
# Transporting actual closed commutators through arbitrary changes of coordinates
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Weights
open Chain
variable {w : J → ℕ}

variable [Fintype J] {K : Type u} [Fintype K]

def rectify (k J : Type u) [Field k] [Fintype J] : Series k J →ₗ[k] Free k J :=
  ((pack k J).comp (readList k J)).codRestrict (valid k J) (fun _ => packed _)

theorem rectify_value (x : Free k J) : rectify k J (asFormal x).val = x :=
  Subtype.ext (pack_read (asFormal x).property)

def act (F : Free k J ≃ₐ[k] Free k K) : Series k J →ₗ[k] Series k K :=
  (valid k K).subtype.comp (F.toLinearMap.comp (rectify k J))

omit [Fintype K] in
theorem act_value (F : Free k J ≃ₐ[k] Free k K) (x : Free k J) :
    act F (asFormal x).val = (asFormal (F x)).val := by
  change (asFormal (F (rectify k J (asFormal x).val))).val = _
  rw [rectify_value]

omit [Fintype K] in
theorem act_comm (F : Free k J ≃ₐ[k] Free k K) :
    allComms k (order J) ≤ (allComms k (order K)).comap (act F) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,Q,hp,hq,rfl⟩
  let x : Free k J := (⟨P,hp⟩ : Formal k J)
  let y : Free k J := (⟨Q,hq⟩ : Formal k J)
  change act F (asFormal (x*y-y*x)).val ∈ allComms k (order K)
  rw [act_value,map_sub,map_mul,map_mul]
  exact Submodule.subset_span ⟨_,_,(asFormal (F x)).property,(asFormal (F y)).property,rfl⟩

theorem map_cyclic (F : Free k J ≃ₐ[k] Free k K) {x y : Free k J} (h : CyEq x y) :
    CyEq (F x) (F y) := by
  intro n
  obtain ⟨P,hp,he⟩ := h n
  let z : Free k J := (⟨P,allComms_graded hp⟩ : Formal k J)
  have hz : Van n ((x-y)-z) := by
    intro w hw
    have ht := he w hw
    rw [weightLength] at ht
    rw [map_sub,sub_eq_zero]
    exact ht.symm
  have hu := change_order F hz
  rw [map_sub,map_sub] at hu
  refine ⟨act F P,act_comm F hp,?_⟩
  intro w hw
  rw [weightLength,show act F P = (asFormal (F z)).val from act_value F z]
  have ht := hu w hw
  rw [map_sub] at ht
  exact (sub_eq_zero.mp ht).symm

#print axioms act_comm
#print axioms map_cyclic
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
