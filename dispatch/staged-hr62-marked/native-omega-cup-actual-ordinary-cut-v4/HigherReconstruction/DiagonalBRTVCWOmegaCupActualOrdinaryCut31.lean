import HigherReconstruction.DiagonalBRTVCWOmegaCupRowOrdinary31
import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionZeroCuts31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalRebase31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPostStage31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreLocal31

/-! Exact pre/post ordinary chain maps acting by the literal bounded
cup at the sole nonzero arity-zero Theta cut. This uses the original
Theta and original AtStage arrows, not a separately chosen unit. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open DiagonalTower (Chain)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp move_refl)
open BoundedTheta (thetaChain thetaHomogeneous_positive)
open BoundedSingularPostStage (postStage31 postTerm31)
open BoundedSingularPreStage (pre)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_postTheta_positive31 (r : ℤ) (p m t : ℕ)
    (a : Carrier k A B t r) (f : Chain B.cochain C.cochain) (i : ℤ) :
    boundedCupCut31 k r 0 t 0 p (m+1) a (thetaChain k (A:=B) (B:=C) f) i = 0 := by
  have h : thetaChain k (A:=B) (B:=C) f (m+1) (idx r p t i) = 0 :=
    thetaHomogeneous_positive k (A:=B) (B:=C) 0 f.app m (idx r p t i)
  rw [boundedCupCut31,h,cupRow_zero_right31,LinearMap.comp_zero]

theorem boundedCupCut_preTheta_positive31 (s : ℤ) (p m t : ℕ)
    (f : Chain A.cochain B.cochain) (b : Carrier k B C t s) (i : ℤ) :
    boundedCupCut31 k 0 s 0 t (p+1) m (thetaChain k (A:=A) (B:=B) f) b i = 0 := by
  have h : thetaChain k (A:=A) (B:=B) f (p+1) i = 0 :=
    thetaHomogeneous_positive k (A:=A) (B:=B) 0 f.app p i
  rw [boundedCupCut31,h,cupRow_zero_left31,LinearMap.comp_zero]

theorem boundedCupCut_postTheta31 (r : ℤ) (p t : ℕ)
    (a : Carrier k A B t r) (f : Chain B.cochain C.cochain) (i : ℤ) (x : stage k (A.term i) p) :
    move k C t (congrArg (fun q : ℤ => idx q p t i) (add_zero r))
      (boundedCupCut31 k r 0 t 0 p 0 a (thetaChain k (A:=B) (B:=C) f) i x) =
    postStage31 k (A:=A) (B:=B) (C:=C) f r t a p i x := by
  let j := idx r p t i
  let e := cupIdx31 r 0 p 0 t 0 i
  let h := congrArg (fun q : ℤ => idx q p t i) (add_zero r)
  let G := atZero k (M:=B.term j) (N:=C.term j) (f.app j)
  change move k C t h (move k C t e (cupRow31 k r 0 (a p i) G x)) = _
  calc
    _ = move k C t (e.trans h) (cupRow31 k r 0 (a p i) G x) :=
      move_comp k C t e h _
    _ = _ := by
      change move k C t (rfl : j=j) (cupRow31 k r 0 (a p i) G x) = _
      rw [move_refl,LinearMap.id_apply]
      change cupRow31 k r 0 (a p i) G x = postTerm31 k (B:=B) (C:=C) f t j (a p i x)
      exact cupRow_postOrdinary31 k (M:=A.term i) (N:=B.term j) (P:=C.term j)
        (p:=p) (t:=t) r (a p i) (f.app j) x

theorem ordinaryThetaIncomingRebase31 (s : ℤ) (m t : ℕ) (i : ℤ) :
    idx (0+s) (0+m) (0+t) i = idx s m t i :=
  (cupIdx31 0 s 0 m 0 t i).symm

def boundedCupCut_preTheta_row31 (s : ℤ) (m t : ℕ) (f : Chain A.cochain B.cochain)
    (b : Carrier k B C t s) (i : ℤ) :
    RowAt k (A.term i) (C.term (idx (0+s) (0+m) (0+t) i)) (0+m) (0+t) :=
  boundedCupCut31 k (A:=A) (B:=B) (C:=C) 0 s 0 t 0 m (thetaChain k (A:=A) (B:=B) f) b i

def boundedCupCut_preTheta_normalized31 (s : ℤ) (m t : ℕ) (f : Chain A.cochain B.cochain)
    (b : Carrier k B C t s) (i : ℤ) :
    RowAt k (A.term i) (C.term (idx s m t i)) m t :=
  (arityCast31 k (C.term (idx s m t i)) (Nat.zero_add t)).comp
    ((move k C (0+t) (ordinaryThetaIncomingRebase31 s m t i)).comp
      ((boundedCupCut_preTheta_row31 k (A:=A) (B:=B) (C:=C) s m t f b i).comp
        (arityCast31 k (A.term i) (Nat.zero_add m).symm)))

theorem boundedCupCut_preTheta31 (s : ℤ) (m t : ℕ)
    (f : Chain A.cochain B.cochain) (b : Carrier k B C t s) (i : ℤ) (x : stage k (A.term i) m) :
    boundedCupCut_preTheta_normalized31 k (A:=A) (B:=B) (C:=C) s m t f b i x =
      pre k (A:=A) (B:=B) (C:=C) f s t b m i x := by
  let j := idx s m t i
  let e := cupIdx31 0 s 0 m 0 t i
  let F : RowAt k (A.term i) (B.term i) 0 0 :=
    atZero k (M:=A.term i) (N:=B.term i) (f.app i)
  let y := arityCast31 k (A.term i) (Nat.zero_add m).symm x
  let z := cupRow31 k (M:=A.term i) (N:=B.term i) (P:=C.term j) (p:=0) (m:=m) (t:=0) (uₒ:=t)
    0 s F (b m i) y
  have hc : boundedCupCut_preTheta_row31 k (A:=A) (B:=B) (C:=C) s m t f b i y =
      move k C (0+t) e z := rfl
  change arityCast31 k (C.term j) (Nat.zero_add t)
    (move k C (0+t) e.symm (boundedCupCut_preTheta_row31 k (A:=A) (B:=B) (C:=C) s m t f b i y)) = _
  rw [hc,omegaMove_cancel_apply31 k C (0+t) e]
  change arityCast31 k (C.term j) (Nat.zero_add t) z =
    b m i (atStage k (M:=A.term i) (N:=B.term i) m (f.app i) x)
  exact cupRow_preOrdinary31 k (M:=A.term i) (N:=B.term i) (P:=C.term j) (p:=m) (t:=t)
    s (f.app i) (b m i) x

#print axioms boundedCupCut_postTheta_positive31
#print axioms boundedCupCut_preTheta_positive31
#print axioms boundedCupCut_postTheta31
#print axioms boundedCupCut_preTheta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
