import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicSecondSlotLinear31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The actual second slot finite basis expansion is the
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

theorem originalWeighCoordinateSecondTriple31 (F : Rows k I (Sigma (J I)))
    {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p) (v₀ : J I q → k) (z : J I r)
    (read : ∀ j : J I q, F [⟨p,x⟩,⟨q,j⟩,⟨r,z⟩] =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single x 1) (Pi.single j 1) (Pi.single z 1))) :
    weigh F (word [⟨p,x⟩] * BarTriangular.letter (koszulCoordinateLetters31 q v₀) * word [⟨r,z⟩]) =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single x 1) v₀ (Pi.single z 1)) := by
  let L : (J I q → k) →ₗ[k] Square.Flat k I :=
    (into b false n).comp (originalTransferF3SecondLinear31 A eu ev el er (Pi.single x 1) (Pi.single z 1))
  calc
    _ = ∑ j : J I q, v₀ j • F [⟨p,x⟩,⟨q,j⟩,⟨r,z⟩] := by
      simp only [koszulCoordinateLetters31,map_sum,Finset.mul_sum,Finset.sum_mul,letter_single,
        mul_smul_comm,smul_mul_assoc,← word_append,map_smul,weigh_word]
      rfl
    _ = L (∑ j : J I q, v₀ j • (Pi.single j 1 : J I q → k)) := by
      simp only [map_sum,map_smul,L,LinearMap.comp_apply,originalTransferF3SecondLinear_read31,← read]
    _ = _ := by
      simp only [koszulCoordinateSum31,L,LinearMap.comp_apply,originalTransferF3SecondLinear_read31]

#print axioms originalWeighCoordinateSecondTriple31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
