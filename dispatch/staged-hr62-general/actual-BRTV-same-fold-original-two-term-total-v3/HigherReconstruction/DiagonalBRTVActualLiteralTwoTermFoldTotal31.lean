import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermPsi31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31

/-! For the identical original δ₁ two-term strict object, the actual
finite-support Fold total is the product of its exact degree 0 and -1
slots. This is a split using the original inclusions, not a substitute
two-periodic object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31
open PointRecovery.Morita SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4300

private def literalFoldTwoTermOutColumn31 (Q : Z2.Label F) (i : ℤ) :
    (literalKoszulObj31 Q).base.cochain.X i →ₗ[P k I] twoTermPsiCarrier31 Q :=
  if e : i=0 then (LinearMap.inl (P k I) _ _).comp (castComponent (literalKoszulComplex31 Q) e)
  else if e : i=(-1:ℤ) then (LinearMap.inr (P k I) _ _).comp (castComponent (literalKoszulComplex31 Q) e)
  else 0

def literalFoldTwoTermIntoTotal31 (Q : Z2.Label F) :
    twoTermPsiCarrier31 Q →ₗ[P k I] foldTotalCarrier31 (literalKoszulObj31 Q) :=
  (foldTotalIn31 (literalKoszulObj31 Q) 0).comp (LinearMap.fst _ _ _) +
    (foldTotalIn31 (literalKoszulObj31 Q) (-1)).comp (LinearMap.snd _ _ _)

theorem literalFoldTwoTermIntoTotal_read31 (Q : Z2.Label F) (z : twoTermPsiCarrier31 Q) :
    literalFoldTwoTermIntoTotal31 Q z =
      foldTotalIn31 (literalKoszulObj31 Q) 0 z.1 + foldTotalIn31 (literalKoszulObj31 Q) (-1) z.2 := rfl

def literalFoldTwoTermOutOfTotal31 (Q : Z2.Label F) :
    foldTotalCarrier31 (literalKoszulObj31 Q) →ₗ[P k I] twoTermPsiCarrier31 Q :=
  DirectSum.toModule (P k I) ℤ _ (literalFoldTwoTermOutColumn31 Q)

theorem literalFoldTwoTermOutOfTotal_column31 (Q : Z2.Label F) (i : ℤ)
    (x : (literalKoszulObj31 Q).base.cochain.X i) :
    literalFoldTwoTermOutOfTotal31 Q (foldTotalIn31 (literalKoszulObj31 Q) i x) =
      literalFoldTwoTermOutColumn31 Q i x :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => (literalKoszulObj31 Q).base.cochain.X j)
    (φ:=literalFoldTwoTermOutColumn31 Q) i x

theorem literalFoldTwoTermOutOfTotal_zero31 (Q : Z2.Label F)
    (x : (literalKoszulComplex31 Q).cochain.X 0) :
    literalFoldTwoTermOutOfTotal31 Q (foldTotalIn31 (literalKoszulObj31 Q) 0 x) = (x,0) := by
  have e : (0:ℤ) = 0 := rfl
  have h : literalFoldTwoTermOutColumn31 Q 0 =
      (LinearMap.inl (P k I) ((literalKoszulComplex31 Q).cochain.X 0)
        ((literalKoszulComplex31 Q).cochain.X (-1))).comp (castComponent (literalKoszulComplex31 Q) e) := by
    unfold literalFoldTwoTermOutColumn31
    rw [dif_pos e]
  exact (literalFoldTwoTermOutOfTotal_column31 Q 0 x).trans
    ((LinearMap.congr_fun h x).trans rfl)

theorem literalFoldTwoTermOutOfTotal_minus31 (Q : Z2.Label F)
    (x : (literalKoszulComplex31 Q).cochain.X (-1)) :
    literalFoldTwoTermOutOfTotal31 Q (foldTotalIn31 (literalKoszulObj31 Q) (-1) x) = (0,x) := by
  have h0 : (-1:ℤ) ≠ 0 := by decide
  have e : (-1:ℤ) = -1 := rfl
  have h : literalFoldTwoTermOutColumn31 Q (-1) =
      (LinearMap.inr (P k I) ((literalKoszulComplex31 Q).cochain.X 0)
        ((literalKoszulComplex31 Q).cochain.X (-1))).comp (castComponent (literalKoszulComplex31 Q) e) := by
    unfold literalFoldTwoTermOutColumn31
    rw [dif_neg h0,dif_pos e]
  exact (literalFoldTwoTermOutOfTotal_column31 Q (-1) x).trans
    ((LinearMap.congr_fun h x).trans rfl)

private theorem literalFoldTwoTermOffSupport31 (Q : Z2.Label F) (i : ℤ)
    (hm : i ≠ -1) (h0 : i ≠ 0) : Subsingleton ((literalKoszulObj31 Q).base.cochain.X i) :=
  ordinaryStalkCone31_outside (R:=P k I) (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q)
    Q.down.d₁ i hm h0

theorem literalFoldTwoTermOutOfTotal_left31 (Q : Z2.Label F)
    (x : foldTotalCarrier31 (literalKoszulObj31 Q)) :
    literalFoldTwoTermIntoTotal31 Q (literalFoldTwoTermOutOfTotal31 Q x) = x := by
  have h : (literalFoldTwoTermIntoTotal31 Q).comp (literalFoldTwoTermOutOfTotal31 Q) = LinearMap.id := by
    apply DirectSum.linearMap_ext (P k I)
    intro i
    apply LinearMap.ext
    intro y
    change literalFoldTwoTermIntoTotal31 Q
      (literalFoldTwoTermOutOfTotal31 Q (foldTotalIn31 (literalKoszulObj31 Q) i y)) =
        foldTotalIn31 (literalKoszulObj31 Q) i y
    by_cases h0 : i=0
    · subst i
      rw [literalFoldTwoTermOutOfTotal_zero31,literalFoldTwoTermIntoTotal_read31]
      change foldTotalIn31 (literalKoszulObj31 Q) 0 y +
        foldTotalIn31 (literalKoszulObj31 Q) (-1) 0 = _
      rw [map_zero,add_zero]
    by_cases hm : i=(-1:ℤ)
    · subst i
      rw [literalFoldTwoTermOutOfTotal_minus31,literalFoldTwoTermIntoTotal_read31]
      change foldTotalIn31 (literalKoszulObj31 Q) 0 0 +
        foldTotalIn31 (literalKoszulObj31 Q) (-1) y = _
      rw [map_zero,zero_add]
    have hy : y = 0 := (literalFoldTwoTermOffSupport31 Q i hm h0).allEq y 0
    have hcol : literalFoldTwoTermOutColumn31 Q i = 0 := by
      unfold literalFoldTwoTermOutColumn31
      rw [dif_neg h0,dif_neg hm]
    have ho := literalFoldTwoTermOutOfTotal_column31 Q i y
    rw [hcol,LinearMap.zero_apply] at ho
    calc
      _ = literalFoldTwoTermIntoTotal31 Q 0 := congrArg (literalFoldTwoTermIntoTotal31 Q) ho
      _ = 0 := map_zero _
      _ = _ := ((congrArg (foldTotalIn31 (literalKoszulObj31 Q) i) hy).trans (map_zero _)).symm
  exact LinearMap.congr_fun h x

theorem literalFoldTwoTermOutOfTotal_right31 (Q : Z2.Label F) (z : twoTermPsiCarrier31 Q) :
    literalFoldTwoTermOutOfTotal31 Q (literalFoldTwoTermIntoTotal31 Q z) = z := by
  rw [literalFoldTwoTermIntoTotal_read31,map_add,
    literalFoldTwoTermOutOfTotal_zero31,literalFoldTwoTermOutOfTotal_minus31]
  exact Prod.ext (add_zero z.1) (zero_add z.2)

def literalFoldTwoTermTotalEquiv31 (Q : Z2.Label F) :
    foldTotalCarrier31 (literalKoszulObj31 Q) ≃ₗ[P k I] twoTermPsiCarrier31 Q where
  toLinearMap := literalFoldTwoTermOutOfTotal31 Q
  invFun := literalFoldTwoTermIntoTotal31 Q
  left_inv := literalFoldTwoTermOutOfTotal_left31 Q
  right_inv := literalFoldTwoTermOutOfTotal_right31 Q

#print axioms literalFoldTwoTermOutOfTotal_zero31
#print axioms literalFoldTwoTermOutOfTotal_minus31
#print axioms literalFoldTwoTermTotalEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
