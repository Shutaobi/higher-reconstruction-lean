import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicThirdSlotLinear31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The actual third slot finite basis expansion is the
same native F₃ applied to the corresponding inserted vector. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

theorem originalWeighCoordinateThirdTriple31 (F : Rows k I (Sigma (J I)))
    {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p) (y : J I q) (v₀ : J I r → k)
    (read : ∀ j : J I r, F [⟨p,x⟩,⟨q,y⟩,⟨r,j⟩] =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single x 1) (Pi.single y 1) (Pi.single j 1))) :
    weigh F (word [⟨p,x⟩,⟨q,y⟩] * BarTriangular.letter (koszulCoordinateLetters31 r v₀)) =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single x 1) (Pi.single y 1) v₀) := by
  let L : (J I r → k) →ₗ[k] Square.Flat k I :=
    (into b false n).comp (originalTransferF3ThirdLinear31 A eu ev el er (Pi.single x 1) (Pi.single y 1))
  calc
    _ = ∑ j : J I r, v₀ j • F [⟨p,x⟩,⟨q,y⟩,⟨r,j⟩] := by
      simp only [koszulCoordinateLetters31,map_sum,Finset.mul_sum,letter_single,
        mul_smul_comm,← word_append,map_smul,weigh_word]
      rfl
    _ = L (∑ j : J I r, v₀ j • (Pi.single j 1 : J I r → k)) := by
      simp only [map_sum,map_smul,L,LinearMap.comp_apply,originalTransferF3ThirdLinear_read31,← read]
    _ = _ := by
      simp only [koszulCoordinateSum31,L,LinearMap.comp_apply,originalTransferF3ThirdLinear_read31]

#print axioms originalWeighCoordinateThirdTriple31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
