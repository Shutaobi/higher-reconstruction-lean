import HigherReconstruction.HRMarkedCFActualStepLeibniz31

/-! One term for each original ordered target factor. The same actual
graded action crosses each preceding factor before hitting the selected
factor. This includes the empty product, whose derivative is zero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def cfActualOrderedHitAt31 (P : Palette k I) (r : Option I) :
    (xs : List (Exterior k I)) → Fin xs.length → Exterior k I
  | [], i => Fin.elim0 i
  | x::xs, i => Fin.cases (stepAt P r x * xs.prod)
      (fun j => cfActualStepParity31 r x * cfActualOrderedHitAt31 P r xs j) i

theorem cfActualStep_orderedProduct31 (P : Palette k I) (r : Option I)
    (xs : List (Exterior k I)) :
    stepAt P r xs.prod = ∑ i : Fin xs.length, cfActualOrderedHitAt31 P r xs i := by
  induction xs with
  | nil =>
    change stepAt P r 1 = ∑ i : Fin 0, cfActualOrderedHitAt31 P r [] i
    rw [cfActualStep_unit31,Fin.sum_univ_zero]
  | cons x xs ih =>
    change stepAt P r (x*xs.prod) =
      ∑ i : Fin (xs.length+1), cfActualOrderedHitAt31 P r (x::xs) i
    rw [cfActualStep_leibniz31,Fin.sum_univ_succ]
    simp only [cfActualOrderedHitAt31,Fin.cases_zero,Fin.cases_succ,← Finset.mul_sum]
    rw [ih]

#print axioms cfActualStep_orderedProduct31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
