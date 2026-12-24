import HigherReconstruction.PaperJoins.Sec031ActualAllJAllWordsOriginalOddQTwo
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalQ2CriterionNoGradeInput
import HigherReconstruction.PaperJoins.Sec031OriginalPositiveOddRowsPreserveStrictUnit
import HigherReconstruction.PaperJoins.Sec031ActualOddPrimitiveOverTheSpecifiedEvenFibre

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]


/-- The actual printed first HKR row after the required ordinary-to-suspended
move. All components, all words; the input is the angle data, not a
closedness or comparison law. The primitive is deliberately separate. -/
theorem genuine_original_HKR_cycle_and_literal_restriction31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    let p := Grid.index [j]
    let f := Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])
    f∈oddC P p ∧ δ (dg₁ P) p f=0 ∧ restrict P f=Cut.singleton P o j := by
  let p := Grid.index [j]
  let U := physicalOddCF31 A o P [j]
  let g := wt true P.g
  let f := Unsuspend.move g U
  have gu : HigherReconstruction.Characteristic.ArrayGraded g p U :=
    original_physical_odd_all_graded31 A o P [j]
  have normU := original_physical_odd_positive_normal31 A o P [j] (by simp)
  have member : f∈oddC P p := by
    refine ⟨?_,Unsuspend.shunt_graded g p U gu⟩
    intro w hw
    change koszulSign k (Unsuspend.twist g w) • physicalOddCF31 A o P [j] w=0
    rw [normU w hw,smul_zero]
  have realQ : Unsuspend.Q₂ g 1 p (actualOrdinaryOddProduct31 P) U=0 := by
    simpa [g,p,U,Grid.index] using actual_original_odd_QTwo_all_singletons_all_words31 A o P j
  have closed : δ (dg₁ P) p f=0 :=
    (originalOddSuspendedFirstClosedIffPhysicalQ2NoGrade31 A o P j).mpr realQ
  exact ⟨member,closed,original_named_move_restricts_to_singleton31 A o P j⟩

#print axioms genuine_original_HKR_cycle_and_literal_restriction31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
