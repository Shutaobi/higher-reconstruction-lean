import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeMergeCancellation
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private def epsilonKey31 (X : BoundedCoh R) (hX : K X) : OneIdx K :=
  (⟨X,hX⟩, (0:ℤ))

private theorem epsilonHeadDegree31 (X : BoundedCoh R) (hX : K X) :
    (0:ℤ) = (-1)+1-(epsilonKey31 K X hX).2 := by
  change (0:ℤ) = (-1)+1-0
  decide

private theorem epsilonTailDegree31 (X : BoundedCoh R) (hX : K X) :
    (0:ℤ) = (epsilonKey31 K X hX).2 := rfl

theorem epsilonOutDegree31 : (0:ℤ) = (-1)+1 := by decide

private def epsilonHead31 (X : BoundedCoh R) (hX : K X) :
    Homogeneous (epsilonKey31 K X hX).1.val X ((-1)+1-(epsilonKey31 K X hX).2) :=
  regrade (epsilonHeadDegree31 K X hX) (idHom X)

private def epsilonTail31 (X : BoundedCoh R) (hX : K X) :
    Homogeneous X (epsilonKey31 K X hX).1.val (epsilonKey31 K X hX).2 :=
  regrade (epsilonTailDegree31 K X hX) (idHom X)

def epsilonBlock31 (X : BoundedCoh R) (hX : K X) : (block k K X 1 X (-1) : Type (u+1)) :=
  onePure k K (A:=X) (B:=X) (-1) (epsilonKey31 K X hX) (epsilonHead31 K X hX) (epsilonTail31 K X hX)

def epsilonWord31 (X : BoundedCoh R) (hX : K X) : Word k K X X (-1) :=
  wordIn k K 1 (-1) (epsilonBlock31 k K X hX)

private theorem epsilonRegradeZero31 {p q : ℤ} (e : p = q) :
    regrade e (0 : Homogeneous A B p) = 0 := by
  cases e
  exact regrade_refl_word _

private theorem epsilonHeadDelta31 (X : BoundedCoh R) (hX : K X) :
    delta ((-1)+1-(epsilonKey31 K X hX).2) (epsilonHead31 K X hX) = 0 := by
  unfold epsilonHead31
  rw [delta_regrade_word]
  let e := congrArg (fun z : ℤ => z+1) (epsilonHeadDegree31 K X hX)
  exact (congrArg (fun f : Homogeneous X X ((0:ℤ)+1) => regrade e f)
    (idHom_closed X)).trans (epsilonRegradeZero31 e)

private theorem epsilonTailDelta31 (X : BoundedCoh R) (hX : K X) :
    delta (epsilonKey31 K X hX).2 (epsilonTail31 K X hX) = 0 := by
  unfold epsilonTail31
  rw [delta_regrade_word, idHom_closed, epsilonRegradeZero31]

private theorem epsilonPureZeroHead31 (q : ℤ) (i : OneIdx K) (f : Homogeneous A i.1.val i.2) :
    onePure k K (B:=B) q i 0 f = 0 := by
  change layerIn k K 0 q i
    ((0 : (block k K i.1.val 0 B (q+1-i.2) : Type (u+1))) ⊗ₜ[k] ULift.up f) = 0
  rw [TensorProduct.zero_tmul, map_zero]

private theorem epsilonPureZeroTail31 (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2)) :
    onePure k K (A:=A) q i g 0 = 0 := by
  change layerIn k K 0 q i
    (ULift.up g ⊗ₜ[k] (0 : (block k K A 0 i.1.val i.2 : Type (u+1)))) = 0
  rw [TensorProduct.tmul_zero, map_zero]

theorem epsilonBlock31_merge (X : BoundedCoh R) (hX : K X) :
    mergeOne k K (-1) (epsilonBlock31 k K X hX) =
      (ULift.up (regrade epsilonOutDegree31 (idHom X)) : (block k K X 0 X ((-1)+1) : Type (u+1))) := by
  rw [epsilonBlock31, mergeOne_pure k K (A:=X) (B:=X) (-1) (epsilonKey31 K X hX)
    (epsilonHead31 K X hX) (epsilonTail31 K X hX)]
  have hs : degreeSign k ((-1)+1-(epsilonKey31 K X hX).2) = 1 := by
    change degreeSign k ((-1:ℤ)+1-0) = 1
    rw [show (-1:ℤ)+1-0 = 0 by decide]
    simp [degreeSign]
  rw [hs, map_one, one_smul]
  simp only [epsilonHead31, epsilonTail31, compose_regrade_outer_word, compose_regrade_inner_word,
    concatHomTransport31_trans]
  rw [comp_id_left (idHom X)]
  simp only [concatHomTransport31_trans]

theorem epsilonBlock31_internal (X : BoundedCoh R) (hX : K X) :
    internalOne k K (-1) (epsilonBlock31 k K X hX) = 0 := by
  rw [epsilonBlock31, internalOne_pure k K (A:=X) (B:=X) (-1) (epsilonKey31 K X hX)
    (epsilonHead31 K X hX) (epsilonTail31 K X hX)]
  rw [epsilonHeadDelta31, epsilonTailDelta31, epsilonRegradeZero31,
    epsilonPureZeroHead31, epsilonPureZeroTail31, smul_zero, add_zero]

theorem epsilonWord31_d (X : BoundedCoh R) (hX : K X) :
    wordD31 k K (A:=X) (B:=X) (-1) (epsilonWord31 k K X hX) =
      zeroWord k K (regrade epsilonOutDegree31 (idHom X)) := by
  change wordD31 k K (A:=X) (B:=X) (-1) (wordIn k K 1 (-1) (epsilonBlock31 k K X hX)) =
    wordIn k K 0 ((-1:ℤ)+1) (ULift.up (regrade epsilonOutDegree31 (idHom X)))
  rw [wordD31_wordIn_succ k K (A:=X) (B:=X) (-1) 0,
    internalN_one k K (A:=X) (B:=X) (-1), mergeN_zero k K (A:=X) (B:=X) (-1),
    epsilonBlock31_internal, epsilonBlock31_merge, map_zero, zero_add]

theorem epsilonWord31_d_identity (X : BoundedCoh R) (hX : K X) :
    wordD31 k K (A:=X) (B:=X) (-1) (epsilonWord31 k K X hX) =
      (zeroWord k K (idHom X) : Word k K X X ((-1:ℤ)+1)) := by
  rw [epsilonWord31_d]
  exact congrArg (zeroWord k K) (regrade_refl_word (idHom X))

#print axioms epsilonBlock31
#print axioms epsilonWord31
#print axioms epsilonBlock31_merge
#print axioms epsilonBlock31_internal
#print axioms epsilonWord31_d
#print axioms epsilonWord31_d_identity
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
