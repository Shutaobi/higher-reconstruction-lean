import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31

/-! The current cutoff F has no five-letter Taylor coefficient, so its
defect on the actual five-letter word is precisely the native quadratic
term minus insertion. This is the obstruction before correction. -/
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

theorem originalShortBasisQuintic_oldDefect_formula31 :
    E (word w) = R := by
  have absent : F (word w) = 0 := originalShortBasisWordMap_read31 A w
  simp only [originalPlusTransferDefect31,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.comp_apply,absent,map_zero,zero_add]

#print axioms originalShortBasisQuintic_oldDefect_formula31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
