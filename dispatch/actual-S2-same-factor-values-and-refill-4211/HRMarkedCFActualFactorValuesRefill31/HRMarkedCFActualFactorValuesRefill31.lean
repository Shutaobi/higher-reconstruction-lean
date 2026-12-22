import HigherReconstruction.HRMarkedCFActualFactorValues31
import HigherReconstruction.HRMarkedCFActualCrossTargetRefill31

/-! The actual coefficient operator for either genuine face factor
distributes at the specified original quotient vertex. The proof uses
the already verified Laurent incoming path and noncommutative ordered
product; both the ground-only and positive-aerial factors are covered. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {a m : ℕ}

theorem cfActualFactorValues_refill31 (P : Palette k I) (T : Factor a m)
    (c : T.Axis → Option I) (x : Inputs (Fin a ⊕ Fin m) k I) (t : Fin a ⊕ Fin m)
    {n : ℕ} (y : Fin n → Exterior k I) :
    cfActualFactorValues31 P T c (Function.update x t (List.ofFn y).prod) =
      ∑ j : Fin (cfActualFactorColourList31 T c t).length → Fin n,
        ((cfActualFactorVertices31 a m).map (fun v => if v=t then
          cfActualRefillPath31 P (cfActualFactorColourList31 T c t) j y
          else cfActualFactorTargetRead31 P T c x v)).prod := by
  unfold cfActualFactorValues31
  have h : cfActualFactorTargetRead31 P T c (Function.update x t (List.ofFn y).prod) =
      fun v => if v=t then
        ∑ j : Fin (cfActualFactorColourList31 T c t).length → Fin n,
          cfActualRefillPath31 P (cfActualFactorColourList31 T c t) j y
        else cfActualFactorTargetRead31 P T c x v := by
    funext v
    by_cases hv : v=t
    · subst v
      simp [cfActualFactorTargetRead31]
      rw [cfActualIncoming_refillAll31,cfActualRefillAll_pathSum31]
    · simp only [cfActualFactorTargetRead31,Function.update_of_ne hv,if_neg hv]
  rw [h]
  exact cfOrderedProduct_oneTargetSum31 _ _ Finset.univ _ _ (cfActualFactorVertices_nodup31 a m)
    (cfActualFactorVertices_mem31 t)

#print axioms cfActualFactorValues_refill31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
