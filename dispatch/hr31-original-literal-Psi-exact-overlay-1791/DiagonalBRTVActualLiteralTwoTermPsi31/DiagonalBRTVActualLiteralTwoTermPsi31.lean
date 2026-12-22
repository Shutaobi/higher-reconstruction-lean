import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31

/-! BRTV Construction 2.52 on the actual literal two-term K(P,F) object.
The existing Koszul chain d and degree-minus-one action h fold to the
original actual odd operator, and the very same strict closed map folds
to both parity blocks of the original literal x. This calculation takes
place before any Verdier quotient or comparison with the old S. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev twoTermPsiCarrier31 (Q : Z2.Label F) :=
  (literalKoszulComplex31 Q).cochain.X 0 × (literalKoszulComplex31 Q).cochain.X (-1)

abbrev twoTermPsiParity31 (Q : Z2.Label F) :=
  Q.down.size.part (P k I) 0 × Q.down.size.part (P k I) (-1)

def twoTermPsiChart31 (Q : Z2.Label F) : twoTermPsiCarrier31 Q ≃ₗ[P k I] twoTermPsiParity31 Q :=
  (literalKoszulZero31 Q).prodCongr (literalKoszulMinusOne31 Q)

abbrev twoTermPsiDComponent31 (Q : Z2.Label F) :
    (literalKoszulComplex31 Q).cochain.X (-1) →ₗ[P k I] (literalKoszulComplex31 Q).cochain.X 0 :=
  (literalKoszulComplex31 Q).cochain.d (-1)

abbrev twoTermPsiHComponent31 (Q : Z2.Label F) :
    (literalKoszulComplex31 Q).cochain.X 0 →ₗ[P k I] (literalKoszulComplex31 Q).cochain.X (-1) :=
  (literalKoszulModule31 Q).h 0

def twoTermPsiD31 (Q : Z2.Label F) : twoTermPsiCarrier31 Q →ₗ[P k I] twoTermPsiCarrier31 Q :=
  LinearMap.prod ((twoTermPsiDComponent31 Q).comp (LinearMap.snd _ _ _)) 0

def twoTermPsiH31 (Q : Z2.Label F) : twoTermPsiCarrier31 Q →ₗ[P k I] twoTermPsiCarrier31 Q :=
  LinearMap.prod 0 ((twoTermPsiHComponent31 Q).comp (LinearMap.fst _ _ _))

/-- The literal d+h prescription on the actual bounded two-term object. -/
def twoTermPsiOp31 (Q : Z2.Label F) : twoTermPsiCarrier31 Q →ₗ[P k I] twoTermPsiCarrier31 Q :=
  twoTermPsiD31 Q + twoTermPsiH31 Q

def twoTermLiteralParityOp31 (Q : Z2.Label F) : twoTermPsiParity31 Q →ₗ[P k I] twoTermPsiParity31 Q :=
  LinearMap.prod (Q.down.d₁.comp (LinearMap.snd _ _ _)) (Q.down.d₀.comp (LinearMap.fst _ _ _))

theorem twoTermPsiOp31_read (Q : Z2.Label F) (z : twoTermPsiCarrier31 Q) :
    twoTermPsiChart31 Q (twoTermPsiOp31 Q z) =
      twoTermLiteralParityOp31 Q (twoTermPsiChart31 Q z) := by
  apply Prod.ext
  · change literalKoszulZero31 Q (twoTermPsiDComponent31 Q z.2 + 0) =
      Q.down.d₁ (literalKoszulMinusOne31 Q z.2)
    rw [add_zero]
    exact ordinaryStalkCone31_d_read Q.down.d₁ z.2
  · change literalKoszulMinusOne31 Q (0 + twoTermPsiHComponent31 Q z.1) =
      Q.down.d₀ (literalKoszulZero31 Q z.1)
    rw [zero_add]
    change literalKoszulMinusOne31 Q (literalKoszulH31 Q 0 z.1) =
      Q.down.d₀ (literalKoszulZero31 Q z.1)
    rw [literalKoszulH_zero31,LinearEquiv.apply_symm_apply]

theorem twoTermPsiOp31_read_linear (Q : Z2.Label F) :
    (twoTermPsiChart31 Q).toLinearMap.comp (twoTermPsiOp31 Q) =
      (twoTermLiteralParityOp31 Q).comp (twoTermPsiChart31 Q).toLinearMap :=
  LinearMap.ext (twoTermPsiOp31_read Q)

variable {Q T : Z2.Label F}
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)

/-- Fold the actual strict Koszul Hom already used by the actual
augmented comparison, not a representative chosen after quotienting. -/
def twoTermPsiMap31 : twoTermPsiCarrier31 Q →ₗ[P k I] twoTermPsiCarrier31 T :=
  let g : KoszulHom31 (literalKoszulObj31 Q) (literalKoszulObj31 T) := literalKoszulStrictHom31 x
  LinearMap.prod ((g.val.app 0).comp (LinearMap.fst _ _ _))
    ((g.val.app (-1)).comp (LinearMap.snd _ _ _))

def twoTermLiteralParityMap31 : twoTermPsiParity31 Q →ₗ[P k I] twoTermPsiParity31 T :=
  LinearMap.prod ((Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0).comp (LinearMap.fst _ _ _))
    ((Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1)).comp (LinearMap.snd _ _ _))

theorem twoTermPsiMap31_read (z : twoTermPsiCarrier31 Q) :
    twoTermPsiChart31 T (twoTermPsiMap31 x z) =
      twoTermLiteralParityMap31 x (twoTermPsiChart31 Q z) :=
  Prod.ext (literalKoszulMap_even_read31 x z.1) (literalKoszulMap_odd_read31 x z.2)

theorem twoTermPsiMap31_read_linear :
    (twoTermPsiChart31 T).toLinearMap.comp (twoTermPsiMap31 x) =
      (twoTermLiteralParityMap31 x).comp (twoTermPsiChart31 Q).toLinearMap :=
  LinearMap.ext (twoTermPsiMap31_read x)

theorem twoTermPsiMap31_comm :
    (twoTermPsiMap31 x).comp (twoTermPsiOp31 Q) =
      (twoTermPsiOp31 T).comp (twoTermPsiMap31 x) := by
  apply LinearMap.ext
  intro z
  apply (twoTermPsiChart31 T).injective
  simp only [LinearMap.comp_apply,twoTermPsiMap31_read,twoTermPsiOp31_read]
  exact Prod.ext
    (Z2.literalClosed_d₁31 (algebraMap k (P k I)) x (twoTermPsiChart31 Q z).2)
    (Z2.literalClosed_d₀31 (algebraMap k (P k I)) x (twoTermPsiChart31 Q z).1)

#print axioms twoTermPsiChart31
#print axioms twoTermPsiOp31_read_linear
#print axioms twoTermPsiMap31
#print axioms twoTermPsiMap31_read_linear
#print axioms twoTermPsiMap31_comm
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
