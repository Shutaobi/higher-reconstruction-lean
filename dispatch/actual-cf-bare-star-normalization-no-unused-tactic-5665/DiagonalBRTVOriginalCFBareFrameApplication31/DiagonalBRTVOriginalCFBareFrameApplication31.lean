import HigherReconstruction.DiagonalBRTVOriginalCFBareStarNormalization31
import HigherReconstruction.HRMarkedCFActualTopWeights31
import HigherReconstruction.HHAngularCFMatrixFormula

/-! Use the named CF A.5 on the actual published normalized graph
construction after certifying the same bare chart integrals in the
canonical ordered frames. This is an internal comparison of the
weights and Taylor expressions, not a proof of the real integral
realization or of the analytic Stokes theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart

universe z z'
variable {K : Type z} [Field K] [LinearOrder K]
variable {K' : Type z'} [Field K'] [LinearOrder K']
variable {k : Type} [Field k]
variable (A : Star.Analytic K k) (B : Star.Analytic K' k)

theorem originalCF_normalizedWeights_eq_of_sameBareFrame31 (h : OriginalCFBareFrameRead31 A B) :
    ∀ b m (s : Top b m),
      (A.volumes b m).weight (frame s) = (B.volumes b m).weight (frame s) := by
  have hτ := originalCF_scalarTurn_eq_of_sameBareFrame31 A B h
  intro b m s
  have hi := h b m s
  simp only [originalCFWeight_printed_chart31,map_div₀,map_pow,hτ,hi]

variable {I : Type} [CharZero k] [Fintype I] [DecidableEq I]
variable (o : Weight.Labels I) (P : Palette k I)

theorem originalCF_SevenAtFrame_of_sameBareFrame31 (h : OriginalCFBareFrameRead31 A B)
    (published : PropositionA5 B o P) :
    Seven (Grid.CFSource.B o k) (Cross.Matrix.matrixComponent A o P (fun _ _ => frame)) :=
  (Cross.Matrix.applied A o P (L:=fun _ _ => frame) (fun _ _ => edges_frame)).mpr
    ((dictionary A o P).mp
      (originalCF_A5_of_topWeights31 A B o P (originalCF_normalizedWeights_eq_of_sameBareFrame31 A B h) published))

#print axioms originalCF_normalizedWeights_eq_of_sameBareFrame31
#print axioms originalCF_SevenAtFrame_of_sameBareFrame31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
end
