import HigherReconstruction.MBClean
import HigherReconstruction.KGDiff

/-! The actual Koszul projection and section see the same graded native
carrier. A curvature read in the image of the section first kills the
source coefficient, then makes the obstruction closed. The correction
that cancels this closed obstruction uses the original signed homotopy. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)

theorem originalKoszulObstruction_projectCurvature31 (n : ℤ) (e : (Z).c.X n)
    (v : J I (n+1) → k)
    (h : Assemble.d Z (Assemble.put Z n e) = -(Assemble.put Z (n+1) (A.s (n+1) v))) :
    (Z).c.d n e = 0 ∧ v = 0 := by
  have component : (Z).c.d n e = -(A.s (n+1) v) := by
    apply Assemble.put_inj Z (n+1)
    simpa only [Assemble.d_put,map_neg] using h
  have pd : A.p (n+1) ((Z).c.d n e) = 0 := A.pd n e
  have read : A.p (n+1) ((Z).c.d n e) = -v := by
    rw [component,map_neg,A.ps]
  have zero : v = 0 := neg_eq_zero.mp (read.symm.trans pd)
  exact ⟨by rw [component,zero,map_zero,neg_zero],zero⟩

theorem originalKoszulObstruction_signedCorrection31 (n : ℤ) (e : (Z).c.X (n+1))
    (closed : (Z).c.d (n+1) e = 0) :
    (Z).c.d n (-(A.t n e)) + e - A.s (n+1) (A.p (n+1) e) = 0 := by
  have sdr : (Z).c.d n (A.t n e) + A.t (n+1) ((Z).c.d (n+1) e) =
      e - A.s (n+1) (A.p (n+1) e) := A.deforms n e
  rw [closed,map_zero,add_zero] at sdr
  rw [map_neg,sdr]
  abel

#print axioms originalKoszulObstruction_projectCurvature31
#print axioms originalKoszulObstruction_signedCorrection31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
