import HigherReconstruction.DiagonalWalkRawTerms31
import HigherReconstruction.DiagonalWalkRecursion

/-! The four native signed Walk faces are linear in the complete
coefficient family. The definitions keep the actual native signs and
degrees. The pointwise lemmas compare to the existing Walk faces. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p q n : ℤ} {x y z d t : S}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

def rawTwistLM31 (V : Type*) [AddCommGroup V] [Module k V] (j : ℤ) : V →ₗ[k] V :=
  if j%2=0 then LinearMap.id else -LinearMap.id

theorem rawTwistLM31_apply (V : Type*) [AddCommGroup V] [Module k V] (j : ℤ) (a : V) :
    rawTwistLM31 (k:=k) V j a = twist j a := by
  by_cases h : j%2=0 <;> simp [rawTwistLM31,twist,h]

def rawFrontLM31 (a : Walk L x y) : a.deg+r+1=n → RawTerms31 L r →ₗ[k] (L.hom x y).X n :=
  Walk.rec (motive := fun y a => a.deg+r+1=n → RawTerms31 L r →ₗ[k] (L.hom x y).X n)
    (fun _ => 0)
    (fun {_ _ p} a u _ h =>
      (rawTwistLM31 (k:=k) _ (r*(p-1))).comp
        (((L.m (show p+(u.deg+r)=n by rw [deg_cons] at h; omega)) a).comp
          (rawCoeffEval31 u rfl))) a

theorem rawFrontLM31_apply (a : Walk L x y) (h : a.deg+r+1=n) (f : RawTerms31 L r) :
    rawFrontLM31 a h f = front (rawCoeff31 f) a h := by
  cases a with
  | nil => rfl
  | cons b u => exact rawTwistLM31_apply (k:=k) _ _ _

def rawInsideLM31 (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg + (p-1+u.deg) + r + 1 = n) : RawTerms31 L r →ₗ[k] (L.hom x z).X n :=
  -((rawTwistLM31 (k:=k) _ (v.deg+r)).comp
    (rawSlotEval31 v u (p:=p+1) (by omega) ((L.hom d y).d p a)))

theorem rawInsideLM31_apply (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg + (p-1+u.deg) + r + 1 = n) (f : RawTerms31 L r) :
    rawInsideLM31 v a u h f = inside (rawCoeff31 f) v a u h := by
  unfold rawInsideLM31 inside
  rw [LinearMap.neg_apply, LinearMap.comp_apply, rawTwistLM31_apply, rawSlotEval31_apply]

def rawCollapseLM31 (v : Walk L y z) (a : (L.hom d y).X p) (b : (L.hom t d).X q)
    (u : Walk L x t) (h : v.deg + (p-1+(q-1+u.deg)) + r + 1 = n) :
    RawTerms31 L r →ₗ[k] (L.hom x z).X n :=
  (rawTwistLM31 (k:=k) _ (v.deg+r+(p-1))).comp
    (rawSlotEval31 v u (p:=p+q) (by omega) (L.m rfl a b))

theorem rawCollapseLM31_apply (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom t d).X q) (u : Walk L x t)
    (h : v.deg + (p-1+(q-1+u.deg)) + r + 1 = n) (f : RawTerms31 L r) :
    rawCollapseLM31 v a b u h f = collapse (rawCoeff31 f) v a b u h := by
  unfold rawCollapseLM31 collapse
  rw [LinearMap.comp_apply, rawTwistLM31_apply, rawSlotEval31_apply]

def rawFinalLM31 (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg + (p-1+0) + r + 1 = n) : RawTerms31 L r →ₗ[k] (L.hom x z).X n :=
  -((rawTwistLM31 (k:=k) _ (v.deg+r)).comp
    (((L.m (show v.deg+r+p=n by omega)).flip a).comp (rawCoeffEval31 v rfl)))

theorem rawFinalLM31_apply (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg + (p-1+0) + r + 1 = n) (f : RawTerms31 L r) :
    rawFinalLM31 v a h f = finalFace (rawCoeff31 f) v a h := by
  unfold rawFinalLM31 finalFace
  rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    rawTwistLM31_apply, LinearMap.flip_apply]
  rfl

def rawFollowingLM31 (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d) :
    v.deg + (p-1+u.deg) + r + 1 = n → RawTerms31 L r →ₗ[k] (L.hom x z).X n :=
  Walk.rec (motive := fun d u => (L.hom d y).X p →
      v.deg+(p-1+u.deg)+r+1=n → RawTerms31 L r →ₗ[k] (L.hom x z).X n)
    (fun a h => rawFinalLM31 v a h)
    (fun b u _ a h => rawCollapseLM31 v a b u h) u a

theorem rawFollowingLM31_apply (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg + (p-1+u.deg) + r + 1 = n) (f : RawTerms31 L r) :
    rawFollowingLM31 v a u h f = following (rawCoeff31 f) v a u h := by
  cases u with
  | nil => exact rawFinalLM31_apply v a h f
  | cons b u => exact rawCollapseLM31_apply v a b u h f

#print axioms rawFrontLM31_apply
#print axioms rawInsideLM31_apply
#print axioms rawCollapseLM31_apply
#print axioms rawFinalLM31_apply
#print axioms rawFollowingLM31_apply
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
