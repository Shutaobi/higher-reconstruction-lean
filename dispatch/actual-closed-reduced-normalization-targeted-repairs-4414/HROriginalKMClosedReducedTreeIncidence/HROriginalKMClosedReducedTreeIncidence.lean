import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Basic

/-! The four exact nodes of the reduced original D5 fibre connect
components 0–1, 1–2, 2–3 and 2–4. The fifth component is the
original first-ratio line attached at the translated node. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u

def closedVReducedTreeTail (j : Fin 4) : Fin 5 :=
  match j.val with
  | 0 => 0
  | 1 => 1
  | _ => 2

def closedVReducedTreeHead (j : Fin 4) : Fin 5 := j.succ

def closedVReducedTreeDiff {K : Type u} [AddGroup K] (x : Fin 5 → K) (j : Fin 4) : K :=
  x (closedVReducedTreeHead j) - x (closedVReducedTreeTail j)

theorem closedVReducedTreeDiff_surjective {K : Type u} [AddCommGroup K] :
    Function.Surjective (closedVReducedTreeDiff (K := K)) := by
  intro y
  let x : Fin 5 → K := fun j => match j.val with
    | 0 => 0
    | 1 => y 0
    | 2 => y 0 + y 1
    | 3 => (y 0 + y 1) + y 2
    | _ => (y 0 + y 1) + y 3
  refine ⟨x,?_⟩
  funext j
  fin_cases j
  · change y 0 - 0 = y 0
    exact sub_zero _
  · change (y 0 + y 1) - y 0 = y 1
    exact add_sub_cancel_left _ _
  · change ((y 0 + y 1) + y 2) - (y 0 + y 1) = y 2
    exact add_sub_cancel_left _ _
  · change ((y 0 + y 1) + y 3) - (y 0 + y 1) = y 3
    exact add_sub_cancel_left _ _

#print axioms closedVReducedTreeDiff_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
