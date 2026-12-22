import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalLeftZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalLeftEpsilon31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalEpsilon31

/-! Pointwise preservation of postcomposition is closed under true
native composition. The two original generators satisfy it by the
arbitrary-tail leaves, with all native/target degree casts explicit. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
open PointRecovery.Morita (Table)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def WordTargetIdLaw31 : Prop :=
  ∀ X : BoundedCoh R, G.onZero X X 0 (ULift.up (idHom X)) = T.id (obj X)

def WordTargetPostGood31 {B C : BoundedCoh R} {p : ℤ} (y : Word k K B C p) : Prop :=
  ∀ (A : BoundedCoh R) (q n : ℤ) (e : p+q=n) (x : Word k K A B q),
    wordTargetEval31 k K G A C n (nativeWordTableM31 k K e y x) =
      T.m e (wordTargetEval31 k K G B C p y) (wordTargetEval31 k K G A B q x)

private theorem wordTargetResultCast31 {A B C : O} {p q n t : ℤ}
    (e : p+q=n) (e' : n=t) (x : (T.hom B C).X p) (y : (T.hom A B).X q) :
    cast (congrArg (T.hom A C).X e') (T.m e x y) = T.m (e.trans e') x y := by
  cases e'
  rfl

theorem wordTargetPostGood_zeroWord31 (hg : WordTargetZeroMul31 k K G)
    {B C : BoundedCoh R} {p : ℤ} (g : Homogeneous B C p) :
    WordTargetPostGood31 k K G (zeroWord k K g) := by
  intro A q n e x
  rw [wordTargetEval_nativeM_transport31,wordTargetEval_leftZero31 k K G hg g q x,
    wordTargetEval31_zeroWord]
  exact wordTargetResultCast31 (T:=T) (add_comm p q) ((add_comm q p).trans e)
    (G.onZero B C p (ULift.up g)) (wordTargetEval31 k K G A B q x)

theorem wordTargetEval_epsilon_actual31 (X : BoundedCoh R) (hX : K X)
    (hId : WordTargetIdLaw31 k K G) :
    wordTargetEval31 k K G X X (-1) (epsilonWord31 k K X hX) = G.eps X hX := by
  unfold epsilonWord31 epsilonBlock31
  change wordTargetEval31 k K G X X (-1) (wordIn k K (A:=X) (B:=X) 1 (-1)
      (onePure k K (A:=X) (B:=X) (-1) ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}),(0:ℤ))
        (regrade (rfl : (0:ℤ)=0) (idHom X)) (regrade (rfl : (0:ℤ)=0) (idHom X)))) = G.eps X hX
  simp only [regrade_refl_word]
  exact wordTargetEval31_epsilon_readback k K G X hX (hId X)

theorem wordTargetPostGood_epsilon31 (hId : WordTargetIdLaw31 k K G)
    (X : BoundedCoh R) (hX : K X) :
    WordTargetPostGood31 k K G (epsilonWord31 k K X hX) := by
  intro A q n e x
  rw [wordTargetEval_nativeM_transport31,wordTargetEval_leftEpsilon31 k K G hX (hId X) q x,
    wordTargetEval_epsilon_actual31 k K G X hX hId]
  exact wordTargetResultCast31 (T:=T) (show (-1:ℤ)+q=q+(-1) by omega) ((add_comm q (-1)).trans e)
    (G.eps X hX) (wordTargetEval31 k K G A X q x)

theorem wordTargetPostGood_comp31 {B C D : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : Word k K C D p) (x : Word k K B C q)
    (hy : WordTargetPostGood31 k K G y) (hx : WordTargetPostGood31 k K G x) :
    WordTargetPostGood31 k K G (nativeWordTableM31 k K e y x) := by
  intro A r t h w
  let e' : p+(q+r)=t := by omega
  calc
    _ = wordTargetEval31 k K G A D t
        (nativeWordTableM31 k K e' y (nativeWordTableM31 k K rfl x w)) :=
      congrArg (wordTargetEval31 k K G A D t) (nativeWordTableM31_assoc k K e h y x w)
    _ = T.m e' (wordTargetEval31 k K G C D p y)
        (wordTargetEval31 k K G A C (q+r) (nativeWordTableM31 k K rfl x w)) :=
      hy A (q+r) t e' (nativeWordTableM31 k K rfl x w)
    _ = T.m e' (wordTargetEval31 k K G C D p y)
        (T.m rfl (wordTargetEval31 k K G B C q x) (wordTargetEval31 k K G A B r w)) :=
      congrArg (T.m e' (wordTargetEval31 k K G C D p y)) (hx A r (q+r) rfl w)
    _ = T.m h
        (T.m e (wordTargetEval31 k K G C D p y) (wordTargetEval31 k K G B C q x))
        (wordTargetEval31 k K G A B r w) :=
      (T.assoc e h (wordTargetEval31 k K G C D p y)
        (wordTargetEval31 k K G B C q x) (wordTargetEval31 k K G A B r w)).symm
    _ = _ :=
      congrArg (fun z => T.m h z (wordTargetEval31 k K G A B r w)) (hy B q n e x).symm

#print axioms wordTargetPostGood_zeroWord31
#print axioms wordTargetEval_epsilon_actual31
#print axioms wordTargetPostGood_epsilon31
#print axioms wordTargetPostGood_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
