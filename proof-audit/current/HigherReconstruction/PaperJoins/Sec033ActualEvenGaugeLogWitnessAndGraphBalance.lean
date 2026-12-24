import HigherReconstruction.PaperJoins.Sec033ActualRelativePositiveGaugeIntervalAndReach
import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.OddRoofAnyLog
import HigherReconstruction.OddRoofEven

/-! The actual gauge logarithms in either parity. For the even branch
the original existential AnyOrbit.LogWitness retains equality with the
very logarithm of the adjusted Taylor map; the relative property is
therefore derived, not another choice or assertion about that witness. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.BarLog
open HigherReconstruction.Characteristic
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

theorem periodBalanced_graphOperations33 (N : Graph.Network P) (d : Bool) :
    PeriodBalanced33 (Characteristic.Unfold.factor d) (operations P N d) :=
  periodBalanced_of_slot33 (originalUnfolded_is_relative33 d P.g P.g 1 N.m N.grade)

theorem periodBalanced_evenGraph33 (N : Graph.Network P) :
    PeriodBalanced33 1 (evenPoint P N) :=
  (periodBalancedSpace33 (k:=k) (T:=P.S) 1).sub_mem
    (periodBalanced_graphOperations33 P N false) (periodBalanced_muEven33 P)

theorem periodBalanced_oddGraph33 (N : Graph.Network P) :
    PeriodBalanced33 2 (oddPoint P N) :=
  (periodBalancedSpace33 (k:=k) (T:=P.S) 2).sub_mem
    (periodBalanced_graphOperations33 P N true) (periodBalanced_muOdd33 P)

theorem actualAnyRelativeLogWitness33 {j : Side} {M : ℤ} {f X : Arrays P}
    (h : AnyOrbit.LogWitness P j M f X)
    (hf : PeriodBalanced33 (Characteristic.Unfold.factor j.parity) f) :
    PeriodBalanced33 (Characteristic.Unfold.factor j.parity) X := by
  have e : Characteristic.read (logarithm (Gauge.deviation f) h.nil)=X := by
    rw [←h.pack_eq,pack_read]
  rw [←e]
  exact Gauge.relativeActualLogarithm33 hf h.nil

omit [CharZero k] in
private theorem anyRelativeY33 {X U : Arrays P} (d : Bool)
    (hx : PeriodBalanced33 (Characteristic.Unfold.factor d) X)
    (hu : PeriodBalanced33 (Characteristic.Unfold.factor d) U) (n : ℕ) :
    PeriodBalanced33 (Characteristic.Unfold.factor d) (Gauge.Y (wt d P.g) X U n) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Gauge.Y]
    exact periodBalanced_smul33 (periodBalanced_bracket33 d P.g (Characteristic.Unfold.factor d) 0 1
      (by cases d <;> decide) hx ih) _

theorem actualEvenGaugeCoefficients_relative33 {X U : Arrays P}
    (hx : PeriodBalanced33 1 X) (hu : PeriodBalanced33 1 (U-(dg₀ P).m)) :
    (∀ n,PeriodBalanced33 1 (Gauge.correction (dg₀ P) X U n)) ∧
      (∀ n,PeriodBalanced33 1 (Gauge.dt X n)) := by
  have hm : PeriodBalanced33 1 (dg₀ P).m := by
    rw [dg₀_m]
    exact periodBalanced_muEven33 P
  have hb : PeriodBalanced33 1 U := by
    have e := periodBalanced_add33 hu hm
    rwa [sub_add_cancel] at e
  constructor
  · rintro (_|n)
    · exact hu
    · exact anyRelativeY33 P false hx hb (n+1)
  · rintro (_|n)
    · exact (periodBalancedSpace33 (k:=k) (T:=P.S) 1).neg_mem hx
    · exact periodBalanced_zero33 1

#print axioms periodBalanced_graphOperations33
#print axioms periodBalanced_evenGraph33
#print axioms periodBalanced_oddGraph33
#print axioms actualAnyRelativeLogWitness33
#print axioms actualEvenGaugeCoefficients_relative33
end HigherReconstruction.OddRoof.Taylor.Prism
