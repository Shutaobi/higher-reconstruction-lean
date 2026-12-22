import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsThroughFiveIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordMapThroughFiveWeight31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectWeight31

/-! Projection of the actual corrected native six-letter obstruction to
its one supported integer component, with its original Assemble.put.
Neither closure nor current insertion-square vanishing is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical DirectSum
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "B₊" => (insertionBar g m₊)
local notation "U₊" => (LinearMap.comp B₊ B₊)
variable (a d e f y z : Sigma (J I))
local notation "w₆" => ([a,d,e,f,y,z] : List (Sigma (J I)))
local notation "n₆" => (degree g w₆+1)

def originalShortBasisSexticObstructionCochain31 : (Z).c.X (n₆+1) :=
  (show Assemble.Total Z from E₊ (word w₆)) (n₆+1)

theorem originalShortBasisSexticObstructionCochain_read31 :
    E₊ (word w₆) =
      Assemble.put Z (n₆+1) (originalShortBasisSexticObstructionCochain31 A a d e f y z) := by
  have weight : E₊ (word w₆) ∈ (X).W (n₆+1) := by
    rw [show n₆+1 = degree g w₆+2 by omega]
    exact originalPlusTransferDefect_weight31 X g m₊ F₊
      (originalShortBasisWordMapThroughFive_weight31 A)
      (originalShortBasisInsertionThroughFive_grade31 A) w₆
  obtain ⟨x,hx⟩ := weight
  have read : originalShortBasisSexticObstructionCochain31 A a d e f y z = x := by
    change (show Assemble.Total Z from E₊ (word w₆)) (n₆+1) = x
    simpa only [Assemble.put, DirectSum.lof_apply] using
      (congrArg (fun u : Assemble.Total Z => u (n₆+1)) hx).symm
  rw [read]
  exact hx.symm

#print axioms originalShortBasisSexticObstructionCochain31
#print axioms originalShortBasisSexticObstructionCochain_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
