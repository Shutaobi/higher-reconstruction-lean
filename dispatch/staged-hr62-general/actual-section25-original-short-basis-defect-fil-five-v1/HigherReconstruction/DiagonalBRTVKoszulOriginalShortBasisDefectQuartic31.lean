import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectOfFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuarticWordRelation31

/-! The four-letter input is the complete same-word relation, including
all actual source insertions, not the pointwise B4 computation alone. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
local notation "E" => (originalPlusTransferDefect31 X g m F)

theorem originalShortBasisDefect_quartic31 (a d e f : Sigma (J I)) :
    E (word [a,d,e,f]) = 0 := by
  rcases a with ⟨p,i⟩
  rcases d with ⟨q,j⟩
  rcases e with ⟨r,l⟩
  rcases f with ⟨s,o⟩
  exact originalShortBasisDefect_ofFlat31 A [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩,⟨s,o⟩]
    (originalShortBasisFlat_relationFour31 A i j l o)

#print axioms originalShortBasisDefect_quartic31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
