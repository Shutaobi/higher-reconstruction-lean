import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectOfFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisLowRows31

/-! The two- and three-letter equations on the very same cutoff B,F,
with the actual original Flat word relations as the only row inputs. -/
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

theorem originalShortBasisDefect_binary31 (a d : Sigma (J I)) :
    E (word [a,d]) = 0 := by
  rcases a with ⟨p,i⟩
  rcases d with ⟨q,j⟩
  exact originalShortBasisDefect_ofFlat31 A [⟨p,i⟩,⟨q,j⟩]
    (originalShortBasisFlat_relationTwo31 A i j)

theorem originalShortBasisDefect_ternary31 (a d e : Sigma (J I)) :
    E (word [a,d,e]) = 0 := by
  rcases a with ⟨p,i⟩
  rcases d with ⟨q,j⟩
  rcases e with ⟨r,l⟩
  exact originalShortBasisDefect_ofFlat31 A [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]
    (originalShortBasisFlat_relationThree31 A i j l)

#print axioms originalShortBasisDefect_binary31
#print axioms originalShortBasisDefect_ternary31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
