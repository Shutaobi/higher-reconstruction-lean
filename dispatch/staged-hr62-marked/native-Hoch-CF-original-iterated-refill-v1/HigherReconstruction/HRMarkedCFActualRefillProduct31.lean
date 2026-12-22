import HigherReconstruction.HRMarkedCFActualRefillState31

/-! On the actual ordered tuple of target factors each branch is the
product after precisely its own target replacement; sum all choices
with the actual even/exterior differential. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem cfActualRefillProd_zero31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin (n+1) → Exterior k I) :
    (List.ofFn (cfActualRefillState31 P r x 0)).prod =
      stepAt P r (x 0) * (List.ofFn (fun i : Fin n => x i.succ)).prod := by
  have hz : (fun i : Fin n => cfActualRefillState31 P r x 0 i.succ) =
      (fun i : Fin n => x i.succ) :=
    funext fun i => cfActualRefillState_zero_succ31 P r x i
  rw [List.ofFn_succ,List.prod_cons,cfActualRefillState_zero_zero31,hz]

theorem cfActualRefillProd_succ31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin (n+1) → Exterior k I) (j : Fin n) :
    (List.ofFn (cfActualRefillState31 P r x j.succ)).prod =
      cfActualStepParity31 r (x 0) *
        (List.ofFn (cfActualRefillState31 P r (fun i : Fin n => x i.succ) j)).prod := by
  have hs : (fun i : Fin n => cfActualRefillState31 P r x j.succ i.succ) =
      cfActualRefillState31 P r (fun i : Fin n => x i.succ) j :=
    funext fun i => cfActualRefillState_succ_succ31 P r x j i
  rw [List.ofFn_succ,List.prod_cons,cfActualRefillState_succ_zero31,hs]

theorem cfActualStep_refillProduct31 (P : Palette k I) (r : Option I)
    {n : ℕ} (x : Fin n → Exterior k I) :
    stepAt P r (List.ofFn x).prod =
      ∑ j : Fin n, (List.ofFn (cfActualRefillState31 P r x j)).prod := by
  induction n with
  | zero => simp [cfActualStep_unit31]
  | succ n ih =>
    calc
      _ = stepAt P r (x 0) * (List.ofFn (fun i : Fin n => x i.succ)).prod +
          cfActualStepParity31 r (x 0) *
            stepAt P r (List.ofFn (fun i : Fin n => x i.succ)).prod := by
              rw [List.ofFn_succ,List.prod_cons,cfActualStep_leibniz31]
      _ = _ := by
        rw [Fin.sum_univ_succ,cfActualRefillProd_zero31,ih,Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => (cfActualRefillProd_succ31 P r x j).symm)

#print axioms cfActualRefillProd_zero31
#print axioms cfActualRefillProd_succ31
#print axioms cfActualStep_refillProduct31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
