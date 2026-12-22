import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31
import HigherReconstruction.HHBarUnfoldBase

/-! The actual cutoff's operation raises the suspended integer degree
by one. Each nonzero branch reads the same two-, three- or four-slot
coordinate grade. Parity is a consequence, not a substitute for the
integer statement; no Minimal or source-square assumption occurs. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular
open HigherReconstruction.Characteristic.Unfold
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

theorem originalShortBasisOps_integerGrade31 (w : List (Sigma (J I))) (c : Sigma (J I))
    (h : c ∈ (m w).support) : wgt c = degree wgt w + 1 := by
  match w with
  | [] =>
    change c ∈ (0 : Letters k (Sigma (J I))).support at h
    simp at h
  | [_] =>
    change c ∈ (0 : Letters k (Sigma (J I))).support at h
    simp at h
  | [a,d] => exact originalShortM2Basis_grade31 A a d c h
  | [a,d,e] => exact originalShortM3Basis_grade31 A a d e c h
  | [a,d,e,f] => exact originalShortM4Basis_grade31 A a d e f c h
  | _::_::_::_::_::_ =>
    change c ∈ (0 : Letters k (Sigma (J I))).support at h
    simp at h

theorem originalShortBasisOps_parity31 : Parity wgt wgt 1 m := by
  intro w c h
  change wgt c % 2 = (degree wgt w + 1) % 2
  rw [originalShortBasisOps_integerGrade31 A w c h]

#print axioms originalShortBasisOps_integerGrade31
#print axioms originalShortBasisOps_parity31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
