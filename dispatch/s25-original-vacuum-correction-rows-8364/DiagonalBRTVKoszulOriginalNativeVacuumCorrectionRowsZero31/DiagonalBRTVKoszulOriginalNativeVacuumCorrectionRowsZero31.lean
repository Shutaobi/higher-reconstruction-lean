import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeVacuumDefectZero31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! On the same native word, read its actual grade-(degree+2)
obstruction in Assemble.Total. The installed correction uses exactly
the original negative homotopy and the original projected letter row. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

theorem originalKoszulNative_vacuumStepRowsZero31 (A : Retraction b)
    (m : Ops k (Sigma (J I))) (F : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (hm : BarNormalizedDefect.UnitOps g vac m) (hF : DGSide.Lift.Unital vac F)
    (w : List (Sigma (J I))) (hv : vac ∈ w) (long : 2 ≤ w.length) :
    let n := degree g w + 1
    let o : (Z).c.X (n+1) :=
      (show Assemble.Total Z from originalPlusTransferDefect31 X g m F (word w)) (n+1)
    o = 0 ∧ -(A.t n o) = 0 ∧ koszulCoordinateLetters31 (n+1) (A.p (n+1) o) = 0 := by
  let n := degree g w + 1
  let o : (Z).c.X (n+1) :=
    (show Assemble.Total Z from originalPlusTransferDefect31 X g m F (word w)) (n+1)
  change o = 0 ∧ -(A.t n o) = 0 ∧ koszulCoordinateLetters31 (n+1) (A.p (n+1) o) = 0
  have defectZero : (show Assemble.Total Z from originalPlusTransferDefect31 X g m F (word w)) = 0 :=
    originalKoszulNative_defectVacuumZero31 m F hm hF w hv long
  have coordZero : o = 0 := by
    calc
      o = (0 : Assemble.Total Z) (n+1) :=
        congrArg (fun x : Assemble.Total Z => x (n+1)) defectZero
      _ = 0 := rfl
  refine ⟨coordZero,?_,?_⟩
  · rw [coordZero,map_zero,neg_zero]
  · simp only [coordZero,map_zero,koszulCoordinateLetters31,Pi.zero_apply,
      Finsupp.single_zero,Finset.sum_const_zero]

#print axioms originalKoszulNative_vacuumStepRowsZero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
