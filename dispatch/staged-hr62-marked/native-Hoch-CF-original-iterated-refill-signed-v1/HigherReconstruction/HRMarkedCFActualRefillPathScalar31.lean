import HigherReconstruction.HRMarkedCFActualRefillIncoming31

/-! The complete actual CF refill path respects distinct scalar factors
on the distinct ordered input coordinates. It uses only linearity of the
original step and involution and the actual noncommutative product. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem cfActualRefillState_smul31 (P : Palette k I) (r : Option I) {n : ℕ}
    (s : Fin n → k) (x : Fin n → Exterior k I) (j i : Fin n) :
    cfActualRefillState31 P r (fun q => s q • x q) j i =
      s i • cfActualRefillState31 P r x j i := by
  by_cases h : i<j
  · simp only [cfActualRefillState31,if_pos h]
    cases r with
    | none => rfl
    | some t => exact map_smul grade (s i) (x i)
  · by_cases he : i=j
    · simp only [cfActualRefillState31,if_neg h,if_pos he,map_smul]
    · simp only [cfActualRefillState31,if_neg h,if_neg he]

theorem cfActualRefillPath_scale31 (P : Palette k I) {n : ℕ}
    (rs : List (Option I)) (p : Fin rs.length → Fin n)
    (s : Fin n → k) (x : Fin n → Exterior k I) :
    cfActualRefillPath31 P rs p (fun i => s i • x i) =
      (∏ i, s i) • cfActualRefillPath31 P rs p x := by
  induction rs generalizing x with
  | nil => exact CF.product_smul s x
  | cons r rs ih =>
    let j := p (0 : Fin (rs.length+1))
    have e : cfActualRefillState31 P r (fun i => s i • x i) j =
        fun i => s i • cfActualRefillState31 P r x j i :=
      funext fun i => cfActualRefillState_smul31 P r s x j i
    change cfActualRefillPath31 P rs (fun i => p i.succ)
        (cfActualRefillState31 P r (fun i => s i • x i) j) =
      (∏ i, s i) • cfActualRefillPath31 P rs (fun i => p i.succ) (cfActualRefillState31 P r x j)
    rw [e]
    exact ih (fun i => p i.succ) (cfActualRefillState31 P r x j)

#print axioms cfActualRefillState_smul31
#print axioms cfActualRefillPath_scale31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
