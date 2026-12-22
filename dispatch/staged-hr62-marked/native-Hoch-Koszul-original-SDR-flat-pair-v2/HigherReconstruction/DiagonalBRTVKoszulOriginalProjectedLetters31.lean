import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Encode the actual projected binary coefficient in the original suspended
letter space. Its weigh is exactly the original unary lift, not an abstract
bar comparator. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

def koszulProjectedLetters31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : J I q → k) : Letters k (Sigma (J I)) :=
  ∑ j : J I n, Finsupp.single (⟨n,j⟩ : Sigma (J I)) (koszulTransferM231 A e x y j)

private theorem koszulSingleSum31 (n : ℤ) (v : J I n → k) :
    (∑ j : J I n, v j • (Pi.single j 1 : J I n → k)) = v := by
  funext i
  simp [Pi.single_apply]

theorem koszulWeighProjectedLetters31 (F : Rows k I (Sigma (J I)))
    (hfirst : ∀ n (j : J I n), into b false n (A.s n (Pi.single j 1)) = F [⟨n,j⟩])
    {p q n : ℤ} (e : p+q=n) (x : J I p → k) (y : J I q → k) :
    weigh F (BarTriangular.letter (koszulProjectedLetters31 A e x y)) =
      into b false n (A.s n (koszulTransferM231 A e x y)) := by
  let v := koszulTransferM231 A e x y
  calc
    _ = ∑ j : J I n, v j • into b false n (A.s n (Pi.single j 1)) := by
      simp only [koszulProjectedLetters31,map_sum,letter_single,map_smul,weigh_word,← hfirst,v]
    _ = into b false n (A.s n (∑ j : J I n, v j • (Pi.single j 1 : J I n → k))) := by
      simp only [map_sum,map_smul]
    _ = _ := by rw [koszulSingleSum31]

#print axioms koszulWeighProjectedLetters31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
