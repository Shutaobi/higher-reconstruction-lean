import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31

/-! The two source interior insertions in the literal three-word relation
weigh as the actual F₂ linear maps on the inserted original coefficients. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

theorem koszulWeighCoordinateLeftPair31 (F : Rows k I (Sigma (J I)))
    {p q n : ℤ} (e : p+q=n+1) (v : J I p → k) (y : J I q)
    (read : ∀ j : J I p, F [⟨p,j⟩,⟨q,y⟩] =
      into b false n (koszulTransferF231 A e (Pi.single j 1) (Pi.single y 1))) :
    weigh F (BarTriangular.letter (koszulCoordinateLetters31 p v) * word [⟨q,y⟩]) =
      into b false n (koszulTransferF231 A e v (Pi.single y 1)) := by
  let L : (J I p → k) →ₗ[k] Square.Flat k I :=
    (into b false n).comp (koszulF2FirstLinear31 A e (Pi.single y 1))
  calc
    _ = ∑ j : J I p, v j • F [⟨p,j⟩,⟨q,y⟩] := by
      simp only [koszulCoordinateLetters31,map_sum,Finset.sum_mul,letter_single,
        smul_mul_assoc,← word_append,map_smul,weigh_word]
      rfl
    _ = L (∑ j : J I p, v j • (Pi.single j 1 : J I p → k)) := by
      simp only [map_sum,map_smul,L,LinearMap.comp_apply,koszulF2FirstLinear_read31,← read]
    _ = _ := by
      simp only [koszulCoordinateSum31,L,LinearMap.comp_apply,koszulF2FirstLinear_read31]

theorem koszulWeighCoordinateRightPair31 (F : Rows k I (Sigma (J I)))
    {p q n : ℤ} (e : p+q=n+1) (x : J I p) (v : J I q → k)
    (read : ∀ j : J I q, F [⟨p,x⟩,⟨q,j⟩] =
      into b false n (koszulTransferF231 A e (Pi.single x 1) (Pi.single j 1))) :
    weigh F (word [⟨p,x⟩] * BarTriangular.letter (koszulCoordinateLetters31 q v)) =
      into b false n (koszulTransferF231 A e (Pi.single x 1) v) := by
  let L : (J I q → k) →ₗ[k] Square.Flat k I :=
    (into b false n).comp (koszulF2SecondLinear31 A e (Pi.single x 1))
  calc
    _ = ∑ j : J I q, v j • F [⟨p,x⟩,⟨q,j⟩] := by
      simp only [koszulCoordinateLetters31,map_sum,Finset.mul_sum,letter_single,
        mul_smul_comm,← word_append,map_smul,weigh_word]
      rfl
    _ = L (∑ j : J I q, v j • (Pi.single j 1 : J I q → k)) := by
      simp only [map_sum,map_smul,L,LinearMap.comp_apply,koszulF2SecondLinear_read31,← read]
    _ = _ := by
      simp only [koszulCoordinateSum31,L,LinearMap.comp_apply,koszulF2SecondLinear_read31]

#print axioms koszulWeighCoordinateLeftPair31
#print axioms koszulWeighCoordinateRightPair31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
