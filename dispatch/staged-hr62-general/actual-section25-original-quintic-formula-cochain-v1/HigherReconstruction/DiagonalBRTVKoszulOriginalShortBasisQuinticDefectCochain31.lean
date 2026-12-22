import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticDefectFormula31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectWeight31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeRowOfFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordWeight31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! Take the actual fixed integer component of the literal quintic
obstruction. Its candidate F5 and m5 are the two original SDR reads;
they are not claimed to have been installed in a new word operator. -/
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
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
local notation "E" => (originalPlusTransferDefect31 X g m F)
variable (a d e f y : Sigma (J I))
local notation "w" => ([a,d,e,f,y] : List (Sigma (J I)))
local notation "n" => (degree g w+1)
local notation "R" => (DGSide.quadratic g F (word w) - F (insertionBar g m (word w)))

def originalShortBasisQuinticObstructionCochain31 : (Z).c.X (n+1) :=
  (show Assemble.Total Z from R) (n+1)

theorem originalShortBasisQuinticObstructionCochain_read31 :
    E (word w) = Assemble.put Z (n+1)
      (originalShortBasisQuinticObstructionCochain31 A a d e f y) := by
  have formula : E (word w) = R := originalShortBasisQuintic_oldDefect_formula31 A a d e f y
  have weight : R ∈ (X).W (n+1) := by
    rw [← formula,show n+1 = degree g w+2 by omega]
    exact originalPlusTransferDefect_weight31 X g m F
      (originalShortBasisWordMap_weight31 A)
      (originalPlusInsertion_grade_withoutSquare31 g m (originalShortBasisOps_integerGrade31 A)) w
  obtain ⟨x,hx⟩ := weight
  have read : originalShortBasisQuinticObstructionCochain31 A a d e f y = x := by
    change (show Assemble.Total Z from R) (n+1) = x
    simpa only [Assemble.put,DirectSum.lof_apply] using
      (congrArg (fun u : Assemble.Total Z => u (n+1)) hx).symm
  rw [formula,read]
  exact hx.symm

def originalShortF5BasisCochain31 : (Z).c.X n :=
  -(A.t n (originalShortBasisQuinticObstructionCochain31 A a d e f y))

def originalShortM5BasisRow31 : Letters k (Sigma (J I)) :=
  koszulCoordinateLetters31 (n+1) (A.p (n+1) (originalShortBasisQuinticObstructionCochain31 A a d e f y))

#print axioms originalShortBasisQuinticObstructionCochain_read31
#print axioms originalShortF5BasisCochain31
#print axioms originalShortM5BasisRow31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
