import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicFirstSlotLinear31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! Read the actual first-slot weighted three-letter coefficient.
The input is the finite supported basis expansion of the same native
vector, not an assumed return through an abstract multilinear map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000

theorem originalWeighCoordinateFirstTriple31 (F : Rows k I (Sigma (J I)))
    {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q) (z : J I r)
    (read : ∀ j : J I p, F [⟨p,j⟩,⟨q,y⟩,⟨r,z⟩] =
      into b false n (koszulTransferF331 A eu ev el er
        (Pi.single j 1) (Pi.single y 1) (Pi.single z 1))) :
    weigh F (BarTriangular.letter (koszulCoordinateLetters31 p x) * word [⟨q,y⟩,⟨r,z⟩]) =
      into b false n (koszulTransferF331 A eu ev el er x (Pi.single y 1) (Pi.single z 1)) := by
  let L : (J I p → k) →ₗ[k] Square.Flat k I :=
    (into b false n).comp (originalTransferF3FirstLinear31 A eu ev el er (Pi.single y 1) (Pi.single z 1))
  calc
    _ = ∑ j : J I p, x j • F [⟨p,j⟩,⟨q,y⟩,⟨r,z⟩] := by
      simp only [koszulCoordinateLetters31,map_sum,Finset.sum_mul,letter_single,
        smul_mul_assoc,← word_append,map_smul,weigh_word]
      rfl
    _ = L (∑ j : J I p, x j • (Pi.single j 1 : J I p → k)) := by
      simp only [map_sum,map_smul,L,LinearMap.comp_apply,originalTransferF3FirstLinear_read31,← read]
    _ = _ := by
      simp only [koszulCoordinateSum31,L,LinearMap.comp_apply,originalTransferF3FirstLinear_read31]

#print axioms originalWeighCoordinateFirstTriple31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
