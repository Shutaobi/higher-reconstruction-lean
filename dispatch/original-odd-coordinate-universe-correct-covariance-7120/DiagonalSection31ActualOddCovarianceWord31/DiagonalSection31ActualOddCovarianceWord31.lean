import HigherReconstruction.DiagonalSection31ActualOddStrictSlot31
import HigherReconstruction.DiagonalSection31ActualStrictDiagonalDecoratedWord31
import HigherReconstruction.DiagonalSection31ActualOddLiftedTaylor31

/-! Evaluate the original odd target Taylor series on the actual
diagonal linear expansion. One ordered Clifford sign is common to all
finite terms, and the same signed period character is retained. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof (finiteLinear scaled_diagonal)
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))
variable (P : Palette k I) (R : Palette k J)

theorem actualOddCovarianceWord31 (δ : ℤ) (f : Co k R.S) (w : List (E P)) :
    taylor (lift true R.g R.g δ f) (diagonal (up L P R).toLinearMap (word w)) =
      (((lambda L)^((w.map Prod.snd).sum)).val * koszulSign k (cross true P.g w)) •
        move true R.g (degree (wt true P.g) w + δ)
          (taylor f (diagonal (finiteLinear (downstairs L) P R).toLinearMap (word (w.map Prod.fst)))) := by
  let Z := diagonal (up L P R).toLinearMap (word w)
  have hz : Z ∈ Supported k (fun v => v.map (degreePeriod31 R.g) = w.map (degreePeriod31 P.g)) := by
    apply strictDiagonalDecoratedWord31 (up L P R).toLinearMap
    intro a b h
    have e := actualOddStrictSlotSupport31 L P R a b h
    exact Prod.ext e.2 e.1
  have hf : diagonal forget Z =
      ((lambda L)^((w.map Prod.snd).sum)).val •
        diagonal (finiteLinear (downstairs L) P R).toLinearMap (word (w.map Prod.fst)) := by
    change ((diagonal (forget (k:=k) (A:=R.S))).comp (diagonal (up L P R).toLinearMap)) (word w) = _
    rw [diagonal_comp]
    refine scaled_diagonal _ _ _ ?_ _
    intro a n
    exact actualOddStrictSlotForget31 L P R a n
  change taylor (lift true R.g R.g δ f) Z = _
  rw [liftedTaylorOddDecorated31 P.g R.g δ f w Z hz,hf,map_smul,map_smul,smul_smul]
  rw [mul_comm (koszulSign k (cross true P.g w))]

#print axioms actualOddCovarianceWord31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
