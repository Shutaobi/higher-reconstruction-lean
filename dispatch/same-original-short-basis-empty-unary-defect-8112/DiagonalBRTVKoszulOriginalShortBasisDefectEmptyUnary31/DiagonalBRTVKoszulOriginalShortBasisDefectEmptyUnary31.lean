import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusDefectEmptyUnary31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31
import HigherReconstruction.KGDiff

/-! The original A.s hits the same native closed singleton cochain.
These are exactly the empty and unary rows needed for the finite
initial induction, not zero-square hypotheses. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
local notation "E" => (originalPlusTransferDefect31 X g m F)

theorem originalShortBasisWordMap_empty31 : F (word []) = 0 :=
  originalShortBasisWordMap_read31 A []

theorem originalShortBasisWordMap_unaryClosed31 (a : Sigma (J I)) :
    (X).d (F (word [a])) = 0 := by
  rcases a with ⟨n,j⟩
  have hd : (Z).c.d n (A.s n (Pi.single j 1)) = 0 := A.ds n (Pi.single j 1)
  rw [originalShortBasisWordMap_read31 A]
  change Assemble.d Z (Assemble.put Z n (A.s n (Pi.single j 1))) = 0
  rw [Assemble.d_put,hd,map_zero]

theorem originalShortBasisDefect_empty31 : E (word []) = 0 :=
  originalPlusTransfer_emptyDefect31 X g m F (originalShortBasisWordMap_empty31 A)

theorem originalShortBasisDefect_unary31 (a : Sigma (J I)) :
    E (word [a]) = 0 :=
  originalPlusTransfer_unaryDefect31 X g m F (originalShortBasisWordMap_empty31 A)
    a rfl (originalShortBasisWordMap_unaryClosed31 A a)

#print axioms originalShortBasisWordMap_empty31
#print axioms originalShortBasisWordMap_unaryClosed31
#print axioms originalShortBasisDefect_empty31
#print axioms originalShortBasisDefect_unary31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
