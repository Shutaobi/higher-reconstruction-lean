import HigherReconstruction.HRMarkedCFActualRefillState31
import HigherReconstruction.HHAngularGraphBidegree

/-! The original Laurent bidegree reads the exact Koszul character of
each true prefix factor, and decrements that of the actual chosen
target. The parity used by later arrows is the updated degree. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

open HigherReconstruction.OddRoof.DiscChart

theorem cfActualStepParity_hom31 (P : Palette k I) (r : Option I)
    {x : Exterior k I} {d : Angle.Pair} (h : Angle.Hom x d) :
    cfActualStepParity31 r x = koszulSign k (axisDegree r*d.1) • x := by
  cases r with
  | none =>
    have hz : (2*d.1)%2 = 0 := by omega
    simp [cfActualStepParity31,axisDegree,koszulSign,hz]
  | some j =>
    change grade x = koszulSign k (1*d.1) • x
    rw [one_mul]
    exact grade_piece P h.int

def cfActualRefillUnsigned31 (P : Palette k I) (r : Option I) {n : ℕ}
    (x : Fin n → Exterior k I) (j i : Fin n) : Exterior k I :=
  if i=j then stepAt P r (x i) else x i

def cfActualRefillDegree31 (r : Option I) {n : ℕ}
    (d : Fin n → Angle.Pair) (j i : Fin n) : Angle.Pair :=
  if i=j then d i+(flag r).shift else d i

def cfActualRefillPrefixAt31 (r : Option I) {n : ℕ}
    (d : Fin n → Angle.Pair) (j i : Fin n) : ℤ :=
  if i<j then axisDegree r*(d i).1 else 0

theorem cfActualRefillUnsigned_hom31 (P : Palette k I) (r : Option I) {n : ℕ}
    {x : Fin n → Exterior k I} {d : Fin n → Angle.Pair} (j : Fin n)
    (hx : ∀ i, Angle.Hom (x i) (d i)) (i : Fin n) :
    Angle.Hom (cfActualRefillUnsigned31 P r x j i) (cfActualRefillDegree31 r d j i) := by
  by_cases h : i=j
  · simpa only [cfActualRefillUnsigned31,cfActualRefillDegree31,if_pos h] using
      (Angle.Hom.hit P (hx i) (flag r))
  · simpa only [cfActualRefillUnsigned31,cfActualRefillDegree31,if_neg h] using hx i

theorem cfActualRefillState_signed31 (P : Palette k I) (r : Option I) {n : ℕ}
    {x : Fin n → Exterior k I} {d : Fin n → Angle.Pair} (j : Fin n)
    (hx : ∀ i, Angle.Hom (x i) (d i)) (i : Fin n) :
    cfActualRefillState31 P r x j i =
      koszulSign k (cfActualRefillPrefixAt31 r d j i) • cfActualRefillUnsigned31 P r x j i := by
  by_cases h : i<j
  · have hn : i ≠ j := ne_of_lt h
    simpa only [cfActualRefillState31,cfActualRefillUnsigned31,cfActualRefillPrefixAt31,
      if_pos h,if_neg hn] using cfActualStepParity_hom31 P r (hx i)
  · simp [cfActualRefillState31,cfActualRefillUnsigned31,cfActualRefillPrefixAt31,koszulSign,h]

#print axioms cfActualStepParity_hom31
#print axioms cfActualRefillUnsigned_hom31
#print axioms cfActualRefillState_signed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
