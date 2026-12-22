import HigherReconstruction.DiagonalBRTVKoszulOriginalForwardPair31

/-! The exact frozen source insertion and target quadratic expression
on three letters. Only the true nontrivial cuts remain. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

omit [Fintype I] in
theorem koszulFlatQuadraticThree31 {B : Type} (g : B → ℤ) (F : Rows k I B)
    (empty : F [] = 0) (i j l : B) :
    quadratic g F [i,j,l] =
      koszulSign k (g i) • Square.product (F [i]) (F [j,l]) +
      koszulSign k (g i+g j) • Square.product (F [i,j]) (F [l]) := by
  have hcuts : splits [i,j,l] =
      [([],[i,j,l]),([i],[j,l]),([i,j],[l]),([i,j,l],[])] := rfl
  have z₁ (x : Square.Flat k I) : Square.product 0 x = 0 := by simp [Square.product]
  have z₂ (x : Square.Flat k I) : Square.product x 0 = 0 := by simp [Square.product]
  have hd₁ : degree g [i] = g i := by simp [degree]
  have hd₂ : degree g [i,j] = g i+g j := by simp [degree]
  simp only [quadratic,hcuts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    empty,z₁,z₂,smul_zero,zero_add,add_zero,hd₁,hd₂]

theorem koszulInsertionThree31 {B : Type} (g : B → ℤ) (m : Ops k B)
    (unary : ∀ i, m [i] = 0) (i j l : B) :
    insertionBar g m (word [i,j,l]) =
      BarTriangular.letter (m [i,j]) * word [l] +
        (BarTriangular.letter (m [i,j,l]) +
          koszulSign k (g i) • (word [i] * BarTriangular.letter (m [j,l]))) := by
  have hs : insertionSites [i,j,l] =
      [([],[i],[j,l]),([],[i,j],[l]),([],[i,j,l],[]),([i],[j],[l]),([i],[j,l],[]),([i,j],[l],[])] := rfl
  rw [insertionBar_word,hs]
  have h₀ : koszulSign k 0 = 1 := by simp [koszulSign]
  simp [insertAt,unary,degree,h₀,word_nil]

#print axioms koszulFlatQuadraticThree31
#print axioms koszulInsertionThree31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
