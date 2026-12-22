import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectedLetters31
import HigherReconstruction.HHBarCharHExtUnaryPair

/-! The frozen `Forward.relation` on a pair of actual original frame
letters, after specifying its literal constructed binary rows. This does not
assume or establish the transfer on longer words. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

omit [Fintype I] in
theorem koszulFlatQuadraticPair31 {B : Type} (g : B → ℤ) (F : Rows k I B)
    (empty : F [] = 0) (i j : B) :
    quadratic g F [i,j] = koszulSign k (g i) • Square.product (F [i]) (F [j]) := by
  have hcuts : splits [i,j] = [([],[i,j]),([i],[j]),([i,j],[])] := rfl
  have z₁ (x : Square.Flat k I) : Square.product 0 x = 0 := by simp [Square.product]
  have z₂ (x : Square.Flat k I) : Square.product x 0 = 0 := by simp [Square.product]
  have hd : degree g [i] = g i := by simp [degree]
  simp only [quadratic,hcuts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    empty,z₁,z₂,smul_zero,zero_add,add_zero,hd]

theorem koszulOriginalForwardPair31
    (m : Ops k (Sigma (J I))) (F : Rows k I (Sigma (J I)))
    (unary : ∀ i, m [i] = 0) (empty : F [] = 0)
    (hfirst : ∀ r (l : J I r), into b false r (A.s r (Pi.single l 1)) = F [⟨r,l⟩])
    {p q n : ℤ} (e : p+q=n+1) (i : J I p) (j : J I q)
    (hm : m [⟨p,i⟩,⟨q,j⟩] =
      koszulProjectedLetters31 A e (Pi.single i 1) (Pi.single j 1))
    (hf : F [⟨p,i⟩,⟨q,j⟩] =
      into b false n (koszulTransferF231 A e (Pi.single i 1) (Pi.single j 1))) :
    weigh F (insertionBar (susp (J I)) (-m) (word [⟨p,i⟩,⟨q,j⟩])) =
      -(Square.diff b (F [⟨p,i⟩,⟨q,j⟩]) + quadratic (susp (J I)) F [⟨p,i⟩,⟨q,j⟩]) := by
  have hp : insertionBar (susp (J I)) m (word [⟨p,i⟩,⟨q,j⟩]) =
      BarTriangular.letter (m [⟨p,i⟩,⟨q,j⟩]) :=
    HExt.Unary.Taylor.pair (susp (J I)) unary ⟨p,i⟩ ⟨q,j⟩
  have hq := koszulFlatQuadraticPair31 (susp (J I)) F empty ⟨p,i⟩ ⟨q,j⟩
  rw [SelectedCells.FiniteTw.Composable.signed_insert,LinearMap.neg_apply,map_neg,hp,hm,
    koszulWeighProjectedLetters31 A F hfirst e,hf,hq,← hfirst p i,← hfirst q j]
  exact congrArg (fun x : Square.Flat k I => -x)
    (koszulTransferFlatArityTwo31 A e (Pi.single i 1) (Pi.single j 1)).symm

#print axioms koszulFlatQuadraticPair31
#print axioms koszulOriginalForwardPair31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
