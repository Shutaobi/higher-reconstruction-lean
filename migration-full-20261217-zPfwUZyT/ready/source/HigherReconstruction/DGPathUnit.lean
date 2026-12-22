import HigherReconstruction.DGUnit
import HigherReconstruction.QDFinal

/-!
# The actual unit on every path and on the surviving quiver
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)

namespace Model
variable {q e} (M : Model q e D)

open HigherReconstruction.PCTensor

def identity : Dual k V := M.b.constr k (fun p => if p.arrows=[] then 1 else 0)

theorem identity_apply (p : q.Path) :
    M.identity (M.b p) = if p.arrows=[] then 1 else 0 := M.b.constr_basis _ _ _

theorem identity_t (v : I) (s : List J) : M.identity (M.t v s) = if s=[] then 1 else 0 := by
  by_cases h : q.Composable v s
  · rw [M.valid v s h,M.identity_apply]
  · have hn : s≠[] := by rintro rfl;exact h trivial
    rw [M.invalid v s h,map_zero,if_neg hn]

def unital : D.UnitAt where
  one := M.identity
  grade := by
    apply (M.path_grade _ 0).mpr
    intro p hp
    have hn : p.arrows≠[] := fun he => hp (by rw [he];simp [wordDegree])
    rw [M.identity_apply,if_neg hn]
  left := by
    intro x
    apply M.test_ext
    intro v s
    rw [M.mul_t,sumCuts_only_first]
    · rw [M.identity_t,if_pos rfl,one_mul];rfl
    · intro l r hl
      rw [M.identity_t,if_neg hl,zero_mul]
  right := by
    intro x
    apply M.test_ext
    intro v s
    rw [M.mul_t,sumCuts_only_last]
    · rw [M.identity_t,if_pos rfl,mul_one]
    · intro l r hr
      rw [M.identity_t,if_neg hr,mul_zero]

def deletedOne : q.Miss e → k := M.select M.identity

theorem deleted_one (p : q.Miss e) :
    M.deletedOne p = if p.val.arrows=[] then 1 else 0 := M.identity_apply _

theorem deleted_left (x : q.Miss e → k) : prod q e M.deletedOne x = x := by
  obtain ⟨f,rfl⟩ : ∃ f, M.select f = x := ⟨_,M.select_extend x⟩
  exact (M.select_mul _ _).symm.trans (congrArg M.select (M.unital.left f))

theorem deleted_right (x : q.Miss e → k) : prod q e x M.deletedOne = x := by
  obtain ⟨f,rfl⟩ : ∃ f, M.select f = x := ⟨_,M.select_extend x⟩
  exact (M.select_mul _ _).symm.trans (congrArg M.select (M.unital.right f))

theorem project_unit : M.project.f M.unital.lift = M.deletedOne :=
  (M.project_apply _).trans
    (congrArg M.select (Pieces.Products.put_apply (P:=D.corners.pieces) 0 M.identity))

#print axioms unital
#print axioms project_unit
end Model
end HigherReconstruction.PCDual.Path
