import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeF1CoordinateRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLettersFixedGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31

/-! The actual original cutoff uses its definitional singleton section
on any supported vector of one suspended integer grade. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarDesuspension
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "F" => (originalShortBasisWordMapThroughFour31 A)

theorem originalShortBasisF1_letter_readFixedSuspension31 (j : ℤ)
    (x : Letters k (Sigma (J I))) (h : ∀ a ∈ x.support, susp (J I) a = j) :
    F (BarTriangular.letter x) =
      Assemble.put Z (j+1) (A.s (j+1) (fun c : J I (j+1) => x ⟨j+1,c⟩)) := by
  have hx (a : Sigma (J I)) (ha : a ∈ x.support) : a.1 = j+1 := by
    have e := h a ha
    change a.1-1 = j at e
    omega
  have rebuild := originalKoszulCoordinateLetters_reconstruct_fixedGrade31 (j+1) x hx
  have read := originalKoszulNativeF1_coordinateLetters_read31 A F
    (fun n c => originalShortBasisWordMap_read31 A [⟨n,c⟩])
    (j+1) (fun c : J I (j+1) => x ⟨j+1,c⟩)
  rw [rebuild] at read
  exact read

#print axioms originalShortBasisF1_letter_readFixedSuspension31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
