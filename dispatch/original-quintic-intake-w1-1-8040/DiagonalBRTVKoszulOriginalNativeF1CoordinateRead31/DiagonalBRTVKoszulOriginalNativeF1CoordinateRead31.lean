import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31
import HigherReconstruction.KGSum

/-! The original finite coordinate sum in the actual assembled complex.
This extends literal singleton values linearly, without a weight or
injectivity assumption on the other Taylor rows. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)

theorem originalKoszulNativeF1_coordinateLetters_read31
    (F : Words k (Sigma (J I)) →ₗ[k] Assemble.Total Z)
    (unary : ∀ n (j : J I n), F (word [⟨n,j⟩]) = Assemble.put Z n (A.s n (Pi.single j 1)))
    (n : ℤ) (v : J I n → k) :
    F (BarTriangular.letter (koszulCoordinateLetters31 n v)) =
      Assemble.put Z n (A.s n v) := by
  calc
    _ = ∑ j : J I n, v j • Assemble.put Z n (A.s n (Pi.single j 1)) := by
      simp only [koszulCoordinateLetters31,map_sum,BarTriangular.letter_single,map_smul,unary]
    _ = Assemble.put Z n (A.s n (∑ j : J I n, v j • (Pi.single j 1 : J I n → k))) := by
      simp only [map_sum,map_smul]
    _ = _ := by rw [koszulCoordinateSum31]

#print axioms originalKoszulNativeF1_coordinateLetters_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
