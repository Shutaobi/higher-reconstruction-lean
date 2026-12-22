import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31
import HigherReconstruction.DiagonalBRTVLiteralClosedFromBlocks31

/-! Read back every actual strict map of the same two-term E_Q models
as a closed literal matrix, without choosing any map in the localization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {Q T : Z2.Label F}
variable (f : literalKoszulObj31 Q ⟶ literalKoszulObj31 T)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalKoszulClosedReadEven31 : Q.down.size.part (P k I) 0 →ₗ[P k I] T.down.size.part (P k I) 0 :=
  (literalKoszulZero31 T).toLinearMap.comp ((f.val.app 0).comp (literalKoszulZero31 Q).symm.toLinearMap)

def literalKoszulClosedReadOdd31 : Q.down.size.part (P k I) (-1) →ₗ[P k I] T.down.size.part (P k I) (-1) :=
  (literalKoszulMinusOne31 T).toLinearMap.comp ((f.val.app (-1)).comp (literalKoszulMinusOne31 Q).symm.toLinearMap)

theorem literalKoszulClosedRead_d₁31 (z : Q.down.size.part (P k I) (-1)) :
    literalKoszulClosedReadEven31 f (Q.down.d₁ z) = T.down.d₁ (literalKoszulClosedReadOdd31 f z) := by
  let w := (literalKoszulMinusOne31 Q).symm z
  change literalKoszulZero31 T (f.val.app 0 ((literalKoszulZero31 Q).symm (Q.down.d₁ z))) =
    T.down.d₁ (literalKoszulMinusOne31 T (f.val.app (-1) w))
  have h : (literalKoszulZero31 Q).symm (Q.down.d₁ z) = (literalKoszulComplex31 Q).cochain.d (-1) w :=
    (literalKoszulZero31 Q).injective (((literalKoszulZero31 Q).apply_symm_apply _).trans
      (literalKoszul_d_minusOne31 Q z).symm)
  rw [h]
  calc
    _ = literalKoszulZero31 T ((literalKoszulComplex31 T).cochain.d (-1) (f.val.app (-1) w)) :=
      congrArg (literalKoszulZero31 T) (f.val.comm (-1) w).symm
    _ = _ := literalKoszul_d_read31 T _

theorem literalKoszulClosedRead_d₀31 (z : Q.down.size.part (P k I) 0) :
    literalKoszulClosedReadOdd31 f (Q.down.d₀ z) = T.down.d₀ (literalKoszulClosedReadEven31 f z) := by
  let w := (literalKoszulZero31 Q).symm z
  have h := congrArg (literalKoszulMinusOne31 T) (f.property 0 w)
  change literalKoszulMinusOne31 T (f.val.app (-1) (literalKoszulH31 Q 0 w)) =
    literalKoszulMinusOne31 T (literalKoszulH31 T 0 (f.val.app 0 w)) at h
  rw [literalKoszulH_zero31,literalKoszulH_zero31,LinearEquiv.apply_symm_apply] at h
  have hw : literalKoszulZero31 Q w = z := (literalKoszulZero31 Q).apply_symm_apply z
  rw [hw] at h
  exact h

def literalKoszulClosedRead31 : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0 :=
  Z2.literalClosedFromBlocks31 (literalKoszulClosedReadEven31 f) (literalKoszulClosedReadOdd31 f)
    (literalKoszulClosedRead_d₁31 f) (literalKoszulClosedRead_d₀31 f) (algebraMap k (P k I))

theorem literalKoszulClosedRead_roundtrip31 :
    literalKoszulStrictHom31 (literalKoszulClosedRead31 f) = f := by
  apply KoszulBounded31.hom_ext31
  intro i z
  by_cases h0 : i=0
  · subst i
    apply (literalKoszulZero31 T).injective
    change literalKoszulZero31 T (literalKoszulMap31 (literalKoszulClosedRead31 f) 0 z) =
      literalKoszulZero31 T (f.val.app 0 z)
    rw [literalKoszulMap_even_read31]
    change Z2.literalZeroBlock31 (algebraMap k (P k I))
      (Z2.literalClosedFromBlocks31 (literalKoszulClosedReadEven31 f) (literalKoszulClosedReadOdd31 f)
        (literalKoszulClosedRead_d₁31 f) (literalKoszulClosedRead_d₀31 f) (algebraMap k (P k I))).val
      0 (literalKoszulZero31 Q z) = _
    rw [Z2.literalClosedFromBlocks_even31]
    change literalKoszulZero31 T (f.val.app 0 ((literalKoszulZero31 Q).symm (literalKoszulZero31 Q z))) = _
    rw [LinearEquiv.symm_apply_apply]
  · by_cases hm : i=(-1)
    · subst i
      apply (literalKoszulMinusOne31 T).injective
      change literalKoszulMinusOne31 T (literalKoszulMap31 (literalKoszulClosedRead31 f) (-1) z) =
        literalKoszulMinusOne31 T (f.val.app (-1) z)
      rw [literalKoszulMap_odd_read31]
      change Z2.literalZeroBlock31 (algebraMap k (P k I))
        (Z2.literalClosedFromBlocks31 (literalKoszulClosedReadEven31 f) (literalKoszulClosedReadOdd31 f)
          (literalKoszulClosedRead_d₁31 f) (literalKoszulClosedRead_d₀31 f) (algebraMap k (P k I))).val
        (-1) (literalKoszulMinusOne31 Q z) = _
      rw [Z2.literalClosedFromBlocks_odd31]
      change literalKoszulMinusOne31 T (f.val.app (-1)
        ((literalKoszulMinusOne31 Q).symm (literalKoszulMinusOne31 Q z))) = _
      rw [LinearEquiv.symm_apply_apply]
    · letI : Subsingleton ((literalKoszulObj31 T).base.cochain.X i) :=
        SYStalk.StalkBounded.ordinaryStalkCone31_outside (M:=literalKoszulOdd31 T)
          (N:=literalKoszulEven31 T) T.down.d₁ i hm h0
      exact Subsingleton.elim _ _

#print axioms literalKoszulClosedRead_d₁31
#print axioms literalKoszulClosedRead_d₀31
#print axioms literalKoszulClosedRead_roundtrip31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
