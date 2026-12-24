import HigherReconstruction.PaperJoins.Sec033ActualAllPositiveEtaFreeCFComponentRelativeBalancing
import HigherReconstruction.PaperJoins.Sec033ActualEtaFreeCompleteSelectedSeriesFiniteKeyDensity
import HigherReconstruction.PaperJoins.Sec033ActualOriginalSignedArityLiftPreservesRelativeBalance
import HigherReconstruction.PaperJoins.Sec031TrueCFAFiveOnOriginalAllOrderCompletedOddInputs

/-! Remark3.3 exact actual completed eta-free Taylor arrays: the genuine
selected physical map and signed odd lift, not just its even restriction.
All source values may be completed infinite polyvectors. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow Finset
open scoped Classical BigOperators
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 1200000

/-- The very table used by the accepted original CF A.5 complete proof.
The case n=0 is the actual uncurved selected zero, not augmented μ. -/
theorem originalSelectedEtaFreeRowsBalanced33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (W : ℕ) {n : ℕ} (js : Fin n→Weight.Key I)
    (h : ∀ i,none∉(js i).s) :
    PeriodBalanced33 1 ((Cubic.selected A o P).map (List.ofFn js)) := by
  by_cases hn : n=0
  · subst n
    rw [List.ofFn_zero,((Cubic.selected A o P).certified W).nil]
    exact periodBalanced_zero33 1
  have hpos : 0<n := Nat.pos_of_ne_zero hn
  have he : ∀ i,Weight.eta (js i).s = 0 := fun i=>if_neg (h i)
  have hB := NativeLaurentRead31.originalEtaFreeComponentBalanced33 o P A js hpos he
  have hs := relative_move_preserves_balancing33 false P.g 1 (by decide) hB
  have hu := congrFun (Unsuspend.undo_taylor A o P) (List.ofFn js)
  change Unsuspend.move (wt false P.g) (TaylorAt A o P (List.ofFn js)) =
    Unsuspend.component A o P (List.ofFn js) at hu
  rw [←hu] at hs
  change PeriodBalanced33 1 (Unsuspend.shunt (wt false P.g)
    (Unsuspend.shunt (wt false P.g) (TaylorAt A o P (List.ofFn js)))) at hs
  rw [Unsuspend.shunt_twice] at hs
  have hne : List.ofFn js ≠ [] := by
    intro e
    have len := congrArg List.length e
    simp only [List.length_ofFn,List.length_nil] at len
    exact hn len
  rw [TaylorAt_positive A o P (List.ofFn js) hne] at hs
  exact hs

/-- Completed even Taylor map on the SAME actual positive source spaces;
no claim for absolute eta-containing elements. -/
theorem originalSelectedCompleteEtaFreeEvenBalanced33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {W n : ℕ} (hw : 1<W) (p : Fin n→ℤ) (x : Fin n→LP k I)
    (hx : ∀ i,x i∈Weight.Pos k I W (p i)) (h : ∀ i,Weight.EtaFree33 (x i)) :
    PeriodBalanced33 1 (((Cubic.selected A o P).flow hw).U (List.ofFn (Probe.typed p x))) := by
  let C := Cubic.selected A o P
  have e := originalCompleteEtaFreeNativeBalancedOfKeyRows33 hw C.map (C.certified W)
    (originalSelectedEtaFreeRowsBalanced33 A o P W) p x hx
  rw [etaFreeCompleteValue_identity33 _ _ _ h] at e
  exact e

/-- Completed odd Clifford values on all eta-free actual positive inputs,
with their original all-arity signed continuation operator. -/
theorem originalSelectedCompleteEtaFreeOddBalanced33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {W n : ℕ} (hw : 1<W) (p : Fin n→ℤ) (x : Fin n→LP k I)
    (hx : ∀ i,x i∈Weight.Pos k I W (p i)) (h : ∀ i,Weight.EtaFree33 (x i)) :
    PeriodBalanced33 2 (originalSignedArityLift31 P n
      (((Cubic.selected A o P).flow hw).U (List.ofFn (Probe.typed p x)))) :=
  originalSignedArityLift_relative33 P (originalSelectedCompleteEtaFreeEvenBalanced33 A o P hw p x hx h) n

#print axioms originalSelectedEtaFreeRowsBalanced33
#print axioms originalSelectedCompleteEtaFreeEvenBalanced33
#print axioms originalSelectedCompleteEtaFreeOddBalanced33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
