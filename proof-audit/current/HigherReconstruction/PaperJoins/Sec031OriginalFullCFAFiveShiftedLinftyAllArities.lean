import HigherReconstruction.PaperJoins.Sec031TrueCFAFiveOnOriginalAllOrderCompletedOddInputs
import HigherReconstruction.PaperJoins.Sec031NativeCompletedOddDefectIffActualShiftedLinftyEquation
import HigherReconstruction.PaperJoins.Sec031OriginalActualOddUncurvedZeroSourceEquation
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
variable {k I K : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k] [Field K] [LinearOrder K]

/-- The standard desuspended Taylor relations hold on every tuple of complete,
homogeneous, weight-positive polyvectors.  The differential and target bracket
are those of the original fixed odd Clifford complex, the coefficients are
the original signed integral continuation, and the only formality input is
the polynomial/even Proposition A.5.  This is an off-shell identity: no input
has to solve the Maurer--Cartan equation.  In arity zero it specializes to
the uncurved zero-source equation, not the separate associativity of the
augmented physical zero-aerial graph row. -/
theorem original_A5_actual_odd_completed_shifted_off_shell_identity31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I)
    (cf:Unsuspend.PropositionA5 A o P) {W n:ℕ} (hw:1<W)
    (z:Fin n→Letter k I) (hz:Stage.Shift.admissible W (List.ofFn z)) :
    genuineOddCompleteShiftedLinftyLawAt31
      (originalCompletedOddTaylor31 ((Cubic.selected A o P).flow hw)) o z := by
  apply (original_complete_odd_defect_iff_literal_shifted_Taylor_law31
    (originalSignedArityLift31 P) ((Cubic.selected A o P).flow hw) o z).mp
  cases n with
  | zero => exact original_completed_uncurved_odd_equation_at_empty_tuple31 _ _ _ _ _
  | succ n =>
    exact original_CF_A5_gives_odd_completed_coderivation_at_all_positive_inputs31
      A o P cf hw (Nat.succ_pos n) _ _ (fun i=>hz (z i) (List.mem_ofFn.mpr ⟨i,rfl⟩))

#print axioms original_A5_actual_odd_completed_shifted_off_shell_identity31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
