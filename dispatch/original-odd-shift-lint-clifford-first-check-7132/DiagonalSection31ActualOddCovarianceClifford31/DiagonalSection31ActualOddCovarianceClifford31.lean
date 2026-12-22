import HigherReconstruction.DiagonalSection31ActualOddCovarianceWord31
import HigherReconstruction.DiagonalSection31ActualOddBaseDouble31
import HigherReconstruction.DiagonalSection31ActualOddShiftAll31
import HigherReconstruction.OddRoofSmithSupport

/-! Recover the original *odd* transferred graph from the same finite
transformed core as the ordinary calculation. This uses the concrete
Clifford word formula on both sides, not faithfulness of restriction
on all fixed cochains. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation HigherReconstruction.BarVariation
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
  (finiteLinear finite_graph operation_transfer transformed_grade transformed word_origin)
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))
variable (P : Palette k I) (R : Palette k J)
variable (Y : Graph.Network R)

theorem actualOddCovarianceClifford31 :
    upOps L P R Y = lift true P.g P.g 1 (transformed (downstairs L) P R Y) := by
  funext w
  let r : ℤ := (w.map Prod.snd).sum
  let q := plain (w.map Prod.fst)
  let H := transformed (downstairs L) P R Y
  have Pa : Parity P.g P.g 1 H := transformed_grade (downstairs L) P R Y
  have Pr : Parity R.g R.g 1 Y.m := Y.grade
  let E := diagonal (finiteLinear (downstairs L) P R).toLinearMap (word (w.map Prod.fst))
  let c : k := ((lambda L)^r).val
  let s : k := koszulSign k (cross true P.g w)
  have ht : up L P R (upOps L P R Y w) =
      (c*s) • move true R.g (degree (wt true P.g) w+1) (taylor Y.m E) := by
    change up L P R
      ((up L P R).symm (taylor (lift true R.g R.g 1 Y.m) (diagonal (up L P R).toLinearMap (word w)))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact actualOddCovarianceWord31 L P R 1 Y.m w
  have h₀ : down L P R (lift false P.g P.g 1 H q) =
      taylor (lift false R.g R.g 1 Y.m) (diagonal (down L P R).toLinearMap (word q)) := by
    have h : downOps L P R Y = lift false P.g P.g 1 H := by
      change Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame (downstairs L))
        (operations R Y false) = _
      rw [operation_transfer,finite_graph]
      rfl
    rw [← h]
    exact (down L P R).apply_symm_apply _
  have hn : degree (wt false P.g) q = origin P.g w := degree_plain false P.g _
  have hF : diagonal forget (diagonal (down L P R).toLinearMap (word q)) = E := by
    have h := LaurentRoof.forget_diagonal (downstairs L) P R q
    have hq : (q.map Prod.snd).sum = 0 := by simp [q,plain,Function.comp_def]
    rw [hq,zpow_zero,show (1:kˣ).val=1 from rfl,one_smul] at h
    simpa only [q,plain_fst] using h
  have he : taylor (lift false R.g R.g 1 Y.m) (diagonal (down L P R).toLinearMap (word q)) =
      move false R.g (origin P.g w+1) (taylor Y.m E) := by
    have h := LaurentRoof.lifted_taylor R.g R.g 1 Y.m (LaurentRoof.homogeneous_word (downstairs L) P R q)
    rw [hn,hF] at h
    exact h
  have hpar : ∀ b ∈ (taylor Y.m E).support, R.g b ≡ origin P.g w+1 [ZMOD 2] := by
    -- The finite diagonal lift has the exact exterior word degree.
    have hz : E ∈ Homogeneous k R.g (origin P.g w) := LaurentRoof.finite_word (downstairs L) P R (w.map Prod.fst)
    intro b hb
    obtain ⟨v,hv,hb'⟩ := word_origin Y.m E b (fun v => degree R.g v = origin P.g w) hz hb
    exact (Pr v b hb').trans (show degree R.g v+1 ≡ origin P.g w+1 [ZMOD 2] from by rw [hv])
  have hm := double_move R.g (origin P.g w+1) hpar
  have hD : degree (wt true P.g) w+1 = (origin P.g w+1)+step true*r := by
    rw [degree_wt,charge]
    change origin P.g w + step true*r + 1 = _
    ring
  apply (up L P R).injective
  rw [ht,Pa.clifford,map_smul,actualOddShiftAll31,actualOddBaseDouble31,h₀,he,hm,
    hD,shift_move,smul_smul]
  exact congrArg (fun t : k => t • shift r (move true R.g (origin P.g w+1) (taylor Y.m E)))
    (mul_comm c s)

#print axioms actualOddCovarianceClifford31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
