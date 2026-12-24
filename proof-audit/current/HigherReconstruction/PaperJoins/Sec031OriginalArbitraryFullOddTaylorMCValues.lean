import HigherReconstruction.PaperJoins.Sec031OriginalOddTrueZeroSourceCurvatureGivesFixedMCInAdicLimit
import HigherReconstruction.PaperJoins.Sec031TrueCFAFiveOnOriginalAllOrderCompletedOddInputs
import HigherReconstruction.PaperJoins.Sec031OriginalActualOddUncurvedZeroSourceEquation
import HigherReconstruction.PaperJoins.Sec031ActualCompletedOddWeightedTaylorSumRecoversSameOriginalEvenVertex
import HigherReconstruction.PaperJoins.Sec031TrueSameEvenRestrictionForOriginalActualCubicODDMCUnderRecognizedDR
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow Finset
open Stage.Shift.DR.Simplicial
open scoped Classical BigOperators
variable {k I K : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k] [Field K] [LinearOrder K]

/-- The actual normalized positive Taylor sum on arbitrary (not just cubic)
source Maurer--Cartan vertices.  Both the input and the output may have
infinitely many nonzero homogeneous coefficients. -/
def genuineOriginalFullFixedMCValue31 (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I)
    {W:ℕ} (hw:1<W) (x:Left o W k) : Arrays P :=
  originalPositiveFixedTaylorSum31 ((Cubic.selected A o P).flow hw) x.val
    (((Weight.point_iff o _).mp x.property).1)

/-- No DR input and no a priori MC claim on the candidate target: genuine mixed
formality plus separated completed curvature give MC, at any original source vertex. -/
theorem everyOriginalOddTaylorVertexHasZeroPhysicalCurvature31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) (cf:Unsuspend.PropositionA5 A o P)
    {W:ℕ} (hw:1<W) (x:Left o W k) :
    MC P .fixed (W:ℤ) (genuineOriginalFullFixedMCValue31 A o P hw x) ∧
    MC P .odd (W:ℤ) (genuineOriginalFullFixedMCValue31 A o P hw x) := by
  classical
  let T:=(Cubic.selected A o P).flow hw
  let F:=originalSignedArityLift31 P
  let hp:=((Weight.point_iff o _).mp x.property).1
  have z0 : nativeFixedDividedPointCoefficient31 F T x.val 0=0 := by
    simp [nativeFixedDividedPointCoefficient31,Vertex.divRow,Vertex.plain,T.zero]
  have succ (i:ℕ) : nativeFixedDividedPointCoefficient31 F T x.val (i+1)=
      originalFixedPointRow31 T x.val i := rfl
  have pos:=originalPositiveFixedTaylorCompleteCut31 T x.val hp
  have fixed:MC P .fixed (W:ℤ) (genuineOriginalFullFixedMCValue31 A o P hw x) := by
    apply originalFixedTaylorTakesArbitraryPointBySeparatedCurvature31 F T o x.val x.property _ pos.1
    · intro i
      exact originalSignedArityLiftTakesEachEvenTailToFixedTail31 P i (W:ℤ) (i:ℤ) 1 _
        (Vertex.div_mem T hp i)
    · intro m
      rw [sum_range_succ',z0,add_zero]
      simpa only [succ] using pos.2 m
    · intro n
      cases n with
      | zero => exact original_completed_uncurved_odd_equation_at_empty_tuple31 _ _ _ _ _
      | succ m =>
        exact original_CF_A5_gives_odd_completed_coderivation_at_all_positive_inputs31
          A o P cf (n:=m+1) hw (Nat.succ_pos m)
          (fun _ : Fin (m+1) => (1:ℤ)) (fun _ : Fin (m+1) => x.val) (fun _ => hp)
  exact ⟨fixed,map_MC P (inclusion_DR P (W:ℤ)) fixed⟩

#print axioms everyOriginalOddTaylorVertexHasZeroPhysicalCurvature31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
