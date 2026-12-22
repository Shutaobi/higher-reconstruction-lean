import HigherReconstruction.DiagonalWalkNativeStructureInnerTerms31
import HigherReconstruction.DiagonalWalkScanLast31

/-! The actual local unsigned insertions, multiplied by the
prefix twist, are precisely the two actual internal scan faces. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {p q j n : ℤ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

theorem nativeTwist_add31 {G : Type*} [AddCommGroup G] (s : ℤ) (a b : G) :
    twist s (a+b) = twist s a + twist s b := by
  by_cases hs : s % 2 = 0 <;> simp [twist,hs,add_comm]

theorem nativeTwist_neg31 {G : Type*} [AddCommGroup G] (s : ℤ) (a : G) :
    twist s (-a) = -twist s a := by
  by_cases hs : s % 2 = 0 <;> simp [twist,hs]

theorem nativeTwist_comp31 {G : Type*} [AddCommGroup G] (s t : ℤ) (a : G) :
    twist s (twist t a) = twist (s+t) a := by
  by_cases hs : s % 2 = 0 <;> by_cases ht : t % 2 = 0
  · have hst : (s+t) % 2 = 0 := by omega
    simp [twist,hs,ht,hst]
  · have hst : (s+t) % 2 ≠ 0 := by omega
    simp [twist,hs,ht,hst]
  · have hst : (s+t) % 2 ≠ 0 := by omega
    simp [twist,hs,ht,hst]
  · have hst : (s+t) % 2 = 0 := by omega
    simp [twist,hs,ht,hst]

theorem insideFollowingNativeOne31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom x y).X q) (h : v.deg+(q-1+0)+(p+1)+1=n) :
    inside f v a (.nil x) h + following f v a (.nil x) h =
      twist (v.deg+(p+1)) (endings f (nativeStructure31 L) v (.nil y) (.cons a (.nil x))
        (by rw [deg_nil,deg_cons,deg_nil];omega)) + lastStep31 f v a (.nil x) h := by
  let s := v.deg+(p+1)
  have h' : v.deg+0+(cons a (.nil x)).deg+(p+1+1)=n := by rw [deg_cons,deg_nil];omega
  have e : v.deg+(q+1-1+0)+(p+1)=n := by omega
  let X := Slot f v (.nil x) e ((L.hom x y).d q a)
  have hh : endings f (nativeStructure31 L) v (.nil y) (.cons a (.nil x)) h' = -X :=
    endingsNativeMuOne31 hf v a h' e
  calc
    _ = -twist s X + finalFace f v a h := rfl
    _ = _ := congrArg₂ (·+·) ((nativeTwist_neg31 s X).symm.trans
      (congrArg (twist s) hh.symm)) rfl

theorem insideFollowingNativeTwo31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X q) (b : (L.hom t d).X j) (u : Walk L x t)
    (h : v.deg+(q-1+(j-1+u.deg))+(p+1)+1=n) :
    inside f v a (.cons b u) h + following f v a (.cons b u) h =
      twist (v.deg+(p+1)) (endings f (nativeStructure31 L) v (.nil y) (.cons a (.cons b u))
        (by rw [deg_nil,deg_cons,deg_cons];omega)) + lastStep31 f v a (.cons b u) h := by
  let s := v.deg+(p+1)
  have h' : v.deg+0+(cons a (.cons b u)).deg+(p+1+1)=n := by rw [deg_cons,deg_cons];omega
  have e₁ : v.deg+(q+1-1+(cons b u).deg)+(p+1)=n := by rw [deg_cons];omega
  have e₂ : v.deg+(q+j-1+u.deg)+(p+1)=n := by omega
  let X := Slot f v (.cons b u) e₁ ((L.hom d y).d q a)
  let Y := Slot f v u e₂ (L.m rfl a b)
  have hh : endings f (nativeStructure31 L) v (.nil y) (.cons a (.cons b u)) h' =
      -X+twist (q-1) Y := endingsNativeMuMany31 hf v a b u h' e₁ e₂
  have hm : twist s (-X+twist (q-1) Y) = -twist s X+twist (s+(q-1)) Y := by
    rw [nativeTwist_add31,nativeTwist_neg31,nativeTwist_comp31]
  calc
    _ = -twist s X+twist (s+(q-1)) Y := rfl
    _ = twist s (endings f (nativeStructure31 L) v (.nil y) (.cons a (.cons b u)) h') :=
      hm.symm.trans (congrArg (twist s) hh.symm)
    _ = _ := (add_zero _).symm

theorem insideFollowingNative31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X q) (u : Walk L x d)
    (h : v.deg+(q-1+u.deg)+(p+1)+1=n) :
    inside f v a u h + following f v a u h =
      twist (v.deg+(p+1)) (endings f (nativeStructure31 L) v (.nil y) (.cons a u)
        (by rw [deg_nil,deg_cons];omega)) + lastStep31 f v a u h := by
  cases u with
  | nil => exact insideFollowingNativeOne31 hf v a h
  | cons b u => exact insideFollowingNativeTwo31 hf v a b u h

#print axioms nativeTwist_add31
#print axioms nativeTwist_neg31
#print axioms nativeTwist_comp31
#print axioms insideFollowingNativeOne31
#print axioms insideFollowingNativeTwo31
#print axioms insideFollowingNative31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
