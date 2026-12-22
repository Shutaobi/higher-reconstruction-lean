import HigherReconstruction.HRMarkedCFOriginalCFOneTargetProd31
import HigherReconstruction.HRMarkedCFActualCrossTargetRead31
import HigherReconstruction.HRMarkedCFActualRefillIncoming31

/-! Evaluate the actual Cross target operator with a product plugged into
one specified vertex. The output is the finite sum of the true products
with its incoming arrows reassigned, with all other target values and
their original order unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}

theorem cfActualCrossValues_refill31 (P : Palette k I) (G : Graph b m) (c : Colour b m I)
    (l : List (Slot b m)) (x : Inputs (Vertex b m) k I) (t : Vertex b m)
    {n : ℕ} (y : Fin n → Exterior k I) :
    Cross.values P G c (Function.update x t (List.ofFn y).prod) l =
      ∑ j : Fin (cfActualTargetColourList31 G c l t).length → Fin n,
        ((vertices b m).map (fun v => if v=t then
          cfActualRefillPath31 P (cfActualTargetColourList31 G c l t) j y
          else cfActualTargetRead31 P G c l x v)).prod := by
  rw [cfActualCrossValues_targetRead31]
  have hh : cfActualTargetRead31 P G c l (Function.update x t (List.ofFn y).prod) =
      (fun v => if v=t then
          ∑ j : Fin (cfActualTargetColourList31 G c l t).length → Fin n,
            cfActualRefillPath31 P (cfActualTargetColourList31 G c l t) j y
          else cfActualTargetRead31 P G c l x v) := by
    funext v
    by_cases h : v=t
    · subst v
      simp only [cfActualTargetRead31,Function.update_self,if_pos rfl]
      rw [cfActualIncoming_refillAll31,cfActualRefillAll_pathSum31]
    · simp only [cfActualTargetRead31,Function.update_of_ne h,if_neg h]
  rw [hh]
  exact cfOrderedProduct_oneTargetSum31 _ _ Finset.univ _ _ vertices_unique
    (List.mem_toFinset.mp (by rw [vertices_complete]; exact Finset.mem_univ _))

#print axioms cfActualCrossValues_refill31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
