import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEval31
import HigherReconstruction.DiagonalBRTVBoundedQuotientPureOne
import HigherReconstruction.DiagonalBRTVBoundedHomUnit

/-! Read the literal degree-minus-one generator in the given target.
The source word is the very same pair of identity factors used for the
existing epsilon definition. No source differential is needed here.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open PointRecovery.Morita (Table)

universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)

theorem wordTargetEval31_epsilon_readback (X : BoundedCoh R) (hX : K X)
    (hId : G.onZero X X 0 (ULift.up (idHom X)) = T.id (obj X)) :
    wordTargetEval31 k K G X X (-1) (wordIn k K (A:=X) (B:=X) 1 (-1)
      (onePure k K (A:=X) (B:=X) (-1)
        ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ)) (idHom X) (idHom X))) =
      G.eps X hX := by
  have h := wordTargetEval31_layerIn k K G X X 0 (-1)
    ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ)) (idHom X) (ULift.up (idHom X))
  change wordTargetEval31 k K G X X (-1) (wordIn k K (A:=X) (B:=X) 1 (-1)
        (onePure k K (A:=X) (B:=X) (-1) ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ))
          (idHom X) (idHom X))) =
      T.m (a:=obj X) (b:=obj X) (c:=obj X) (zero_add (-1:ℤ))
        (G.onZero X X 0 (ULift.up (idHom X)))
        (T.m (a:=obj X) (b:=obj X) (c:=obj X) (add_zero (-1:ℤ)) (G.eps X hX)
          (wordTargetEval31 k K G X X 0 (zeroWord k K (idHom X)))) at h
  have hTail : wordTargetEval31 k K G X X 0 (zeroWord k K (idHom X)) = T.id (obj X) :=
    (wordTargetEval31_zeroWord k K G X X 0 (idHom X)).trans hId
  have hu := T.unit (a:=obj X) (b:=obj X) (p:=(-1:ℤ)) (G.eps X hX)
  rw [hId, hTail, hu.2, hu.1] at h
  exact h

#print axioms wordTargetEval31_epsilon_readback
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
