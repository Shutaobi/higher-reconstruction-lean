import HigherReconstruction.PaperJoins.Sec031OriginalUnrestrictedActualCFSevenAllArities
import HigherReconstruction.PaperJoins.Sec031CompleteOddDefectOnOriginalAdmissibleKeys
import HigherReconstruction.PaperJoins.Sec031OriginalPositiveCompletedOddTaylorFixedTailAndUnitForAllRates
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
set_option maxHeartbeats 1000000

/-- Full uncurved Hochschild/Chevalley identity INSIDE THE ORIGINAL FIXED CLIFFORD ROOF,
on arbitrary positive completed polyvectors of the indicated homogeneous degrees. The
only formality hypothesis is the original polynomial/even CF input Proposition A.5;
in particular no odd (7), continuity, or odd L-infinity certificate is assumed. -/
theorem original_CF_A5_gives_odd_completed_coderivation_at_all_positive_inputs31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I)
    (cf:Unsuspend.PropositionA5 A o P) {W n:ℕ} (hw:1<W) (hn:0<n)
    (p:Fin n→ℤ) (x:Fin n→LP k I) (hx:∀i,x i∈Weight.Pos k I W (p i)) :
    actualCompletedFixedDefect31 (originalSignedArityLift31 P)
      ((Cubic.selected A o P).flow hw) o p x=0 := by
  classical
  let C:=Cubic.selected A o P
  let F:=originalSignedArityLift31 P
  let S:=genuineOriginalSuspendedOddRow31 A o P
  have hF (m:ℕ) (s a:ℤ) (v:Arrays P) (h:v∈tail P .even (W:ℤ) s a) :
      F m v∈tail P .fixed (W:ℤ) s a :=
    originalSignedArityLiftTakesEachEvenTailToFixedTail31 P m (W:ℤ) s a v h
  have row (l:List (Weight.Key I)) (ne:l≠[]) : F l.length (C.map l)=S l :=
    (congrArg (F l.length) (TaylorAt_positive A o P l ne).symm).trans
      (originalSignedLiftOnActualSelectedBasis31 A o P l)
  apply originalBasisDetectsTheWholeCompletedOddCoderivation31 F (C.flow hw) o hF
    (Probe.whole hw (C.certified W)) hw p _ x hx
  intro X deg good
  have e : (fun i=>Grid.deg (X i))=p:=funext deg
  subst p
  have originalAtom:=original_complete_odd_defect_on_admissible_keys31 hw C.map S
    (C.certified W) F row o hn X good
  have originalLaw:=(original_odd_CF7_on_all_words_iff_genuine_Hochschild_Linfty_basis_equation31
    A o P hn X).mp (funext (actualOriginalUnrestrictedCF7Law31 A o P cf hn X))
  exact originalAtom.trans (sub_eq_zero.mpr originalLaw)

#print axioms original_CF_A5_gives_odd_completed_coderivation_at_all_positive_inputs31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
