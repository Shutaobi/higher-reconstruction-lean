import HigherReconstruction.DiagonalFibreHomotopy
import HigherReconstruction.DiagonalFibreDifferential
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

/-- This is a projector on the reduced complex, *not* a lifted
idempotent. Its square is homotopic to the identity before reduction. -/
structure Corrector (U : Probe (R k I) p) where
  P : (Maps U U).X 0
  H : (Maps U U).X (-1)
  closed : (Maps U U).d 0 P = 0
  left : read (differential U) * read P = 0
  right : read P * read (differential U) = 0
  deforms : product (zero_add 0) P P - idMap U = (Maps U U).d (-1) H

theorem corrected {F : R k I} (hF : constantCoeff F = 0) (U : Probe (R k I) (curvature F)) :
    Nonempty (Corrector U) := by
  classical
  let d := differential U
  obtain ⟨h,h₁⟩ := odd_inverse d
  have h₂ : read d * read d = 0 := square hF U
  let e : (Maps U U).X 0 := (Maps U U).d (-1) h
  let P : (Maps U U).X 0 := idMap U - e
  have hc : (Maps U U).d 0 P = 0 := by
    have eq : (Maps U U).d 0 e = 0 := (Maps U U).dd (-1) h
    rw [show P = idMap U - e from rfl,map_sub,closed_id,eq,sub_self]
  have hp : read P = 1 - (read d * read h + read h * read d) := by
    rw [show P = idMap U - e from rfl,sub,identity]
    exact congrArg (fun x => 1 - x) (on_minus_one h)
  let z := product (add_zero (-1)) P h
  refine ⟨P,-(z+h),hc,?_,?_,?_⟩
  · change read d * read P = 0
    rw [hp,mul_sub,mul_one,mul_add,← mul_assoc,h₂,zero_mul,zero_add,← mul_assoc,h₁,sub_self]
  · change read P * read d = 0
    rw [hp,sub_mul,one_mul,add_mul,h₁,mul_assoc,h₂,mul_zero,add_zero,sub_self]
  · have hz : (Maps U U).d (-1) z = product (zero_add 0) P e :=
      product_d (add_zero (-1)) P h hc
    have un : product (zero_add 0) P (idMap U) = P := rfl
    have ef : e = idMap U - P := (sub_sub_cancel (idMap U) e).symm
    rw [map_neg,map_add,hz]
    change product (zero_add 0) P P - idMap U = -(product (zero_add 0) P e + e)
    conv_rhs => rw [ef,map_sub,un]
    have eq (x y z : (Maps U U).X 0) : x-y = -(z-x+(y-z)) := by abel
    exact eq _ _ _

#print axioms corrected
end HigherReconstruction.PointRecovery.Fibre
end
