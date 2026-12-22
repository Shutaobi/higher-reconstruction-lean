import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicBalance31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicFrame31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicWeightedPairs31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTripleCuts31

/-! The literal frozen LH Forward.relation on three actual basis letters.
The finitely many required m₂/m₃,F₂/F₃ rows are the constructed original
SDR coefficients. No assumption on any higher row is used here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

theorem koszulOriginalForwardTriple31 (m : Ops k (Sigma (J I))) (F : Rows k I (Sigma (J I)))
    (unary : ∀ i, m [i] = 0) (empty : F [] = 0)
    (hfirst : ∀ r (a : J I r), into b false r (A.s r (Pi.single a 1)) = F [⟨r,a⟩])
    {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (l : J I r)
    (hml : m [⟨p,i⟩,⟨q,j⟩] = koszulProjectedLetters31 A eu (Pi.single i 1) (Pi.single j 1))
    (hmr : m [⟨q,j⟩,⟨r,l⟩] = koszulProjectedLetters31 A ev (Pi.single j 1) (Pi.single l 1))
    (hm₃ : m [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩] =
      koszulCubicLetters31 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1))
    (hfl : F [⟨p,i⟩,⟨q,j⟩] = into b false u (koszulTransferF231 A eu (Pi.single i 1) (Pi.single j 1)))
    (hfr : F [⟨q,j⟩,⟨r,l⟩] = into b false v (koszulTransferF231 A ev (Pi.single j 1) (Pi.single l 1)))
    (hil : ∀ a : J I (u+1), F [⟨u+1,a⟩,⟨r,l⟩] =
      into b false (n+1) (koszulTransferF231 A el (Pi.single a 1) (Pi.single l 1)))
    (hir : ∀ a : J I (v+1), F [⟨p,i⟩,⟨v+1,a⟩] =
      into b false (n+1) (koszulTransferF231 A er (Pi.single i 1) (Pi.single a 1)))
    (hf₃ : F [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩] =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1))) :
    weigh F (insertionBar (susp (J I)) (-m) (word [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩])) =
      -(Square.diff b (F [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]) +
        quadratic (susp (J I)) F [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]) := by
  have il := koszulWeighCoordinateLeftPair31 A F el
    (koszulTransferM231 A eu (Pi.single i 1) (Pi.single j 1)) l hil
  have ir := koszulWeighCoordinateRightPair31 A F er i
    (koszulTransferM231 A ev (Pi.single j 1) (Pi.single l 1)) hir
  have m₃ := koszulWeighCoordinateLetters31 A F hfirst (n+1)
    (koszulTransferM331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1))
  rw [SelectedCells.FiniteTw.Composable.signed_insert,LinearMap.neg_apply,map_neg,
    koszulInsertionThree31 (susp (J I)) m unary,hml,hmr,
    koszulProjectedLetters_coordinate31 A eu,koszulProjectedLetters_coordinate31 A ev,hm₃,
    koszulCubicLetters31,map_add,map_add,map_smul,il,m₃,ir,hf₃,
    koszulFlatQuadraticThree31 (susp (J I)) F empty,← hfirst p i,← hfirst r l,hfl,hfr]
  exact congrArg (fun a : Square.Flat k I => -a)
    (koszulTransferFlatCubicBalance31 A eu ev el er
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)).symm

#print axioms koszulOriginalForwardTriple31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
