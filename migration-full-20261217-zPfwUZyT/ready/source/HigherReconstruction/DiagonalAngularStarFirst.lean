import HigherReconstruction.DiagonalAngularStarRows
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

variable [LinearOrder K]

theorem raw_evaluate (j : Weight.Key I) (w : Fin n → E B) (μ : Measure K k 0 n)
    (hμ : μ.weight (graph n) = (n.factorial:k)⁻¹) :
    evaluate μ (raw B o j.s j.e n) (signs B w) (sample o (fun _ => j) w) =
      B.basic.repr.symm (Cut.singleton B o j (List.ofFn w)) := by
  have h := raw_spec B o j n
  generalize raw B o j.s j.e n = l at h ⊢
  cases h with
  | off m b ne =>
    rw [Cut.singleton_other B o m b ne w,map_zero]
    rfl
  | on m b => exact stars_read B o μ m b w hμ

theorem evaluate_row (js : Fin 1 → Weight.Key I) (w : Fin n → E B) (μ : Measure K k 0 n)
    (hμ : μ.weight (graph n) = (n.factorial:k)⁻¹) :
    mixed o js w μ (rows B o js n) =
      B.basic.repr.symm (Cut.singleton B o (js 0) (List.ofFn w)) := by
  have e : js = fun _ => js 0 := funext fun i => congrArg js (Subsingleton.elim _ _)
  rw [mixed,raw_rows,e]
  exact raw_evaluate B o (js 0) w μ hμ

/-- The sole analytic input for one aerial vertex. Integration is over the
ordered real chart, with the (2π)⁻ⁿ factor in the measure, not in the graph. -/
def Normalized (μ : Measure K k 0 n) : Prop :=
  μ.scalar (μ.integrate (fun x => ∏ i : Fin n, 2 / (x.val (.inr i)^2 + 1))) =
    (n.factorial:k)⁻¹

theorem first_read (js : Fin 1 → Weight.Key I) (w : Fin n → E B) (μ : Measure K k 0 n)
    (hμ : Normalized μ) :
    B.basic.repr (mixed o js w μ (rows B o js n)) =
      Cut.singleton B o (js 0) (List.ofFn w) := by
  rw [evaluate_row B o js w μ ((weight μ).trans hμ),LinearEquiv.apply_symm_apply]

theorem actual_first (js : Fin 1 → Weight.Key I) (w : Fin n → E B) (μ : Measure K k 0 n)
    (hμ : Normalized μ) (W : ℕ) (hj : 1 ≤ Weight.wt W (js 0)) :
    B.basic.repr (mixed o js w μ (rows B o js n)) =
      Cut.actualFirst B o W (Weight.deg (js 0).s (js 0).r)
        (Cut.keyAtom (js 0) 1) (List.ofFn w) := by
  rw [first_read B o js w μ hμ,Cut.singleton_eq B o W _ hj]

#print axioms raw_evaluate
#print axioms evaluate_row
#print axioms first_read
#print axioms actual_first

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

