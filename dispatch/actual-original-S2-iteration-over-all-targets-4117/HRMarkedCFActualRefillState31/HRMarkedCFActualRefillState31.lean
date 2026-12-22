import HigherReconstruction.HRMarkedCFActualStepLeibniz31

/-! One actual target step at a specified ordered input. Earlier input
coefficients carry the true parity involution, not an assumed scalar.
Later factors are unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def cfActualRefillState31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin n → Exterior k I) (j i : Fin n) : Exterior k I :=
  if i < j then cfActualStepParity31 r (x i)
  else if i = j then stepAt P r (x i) else x i

theorem cfActualRefillState_zero_zero31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin (n+1) → Exterior k I) :
    cfActualRefillState31 P r x 0 0 = stepAt P r (x 0) := by
  simp only [cfActualRefillState31,lt_irrefl,if_false,if_pos rfl]

theorem cfActualRefillState_zero_succ31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin (n+1) → Exterior k I) (i : Fin n) :
    cfActualRefillState31 P r x 0 i.succ = x i.succ := by
  simp [cfActualRefillState31]

theorem cfActualRefillState_succ_zero31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin (n+1) → Exterior k I) (j : Fin n) :
    cfActualRefillState31 P r x j.succ 0 = cfActualStepParity31 r (x 0) := by
  simp [cfActualRefillState31]

theorem cfActualRefillState_succ_succ31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin (n+1) → Exterior k I) (j i : Fin n) :
    cfActualRefillState31 P r x j.succ i.succ =
      cfActualRefillState31 P r (fun v => x v.succ) j i := by
  simp only [cfActualRefillState31,Fin.succ_lt_succ_iff,Fin.succ_inj]

#print axioms cfActualRefillState_zero_zero31
#print axioms cfActualRefillState_zero_succ31
#print axioms cfActualRefillState_succ_zero31
#print axioms cfActualRefillState_succ_succ31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
