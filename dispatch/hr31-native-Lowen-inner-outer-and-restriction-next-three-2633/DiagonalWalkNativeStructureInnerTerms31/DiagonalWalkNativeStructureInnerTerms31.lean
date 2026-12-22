import HigherReconstruction.DiagonalWalkNativeStructureInnerSupport31

/-! Read exactly the unary and binary cochain insertions. These are
the literal internal two contributions in the signed prefix scan. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {p q j n : ℤ}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

theorem insertionNativeMuOne31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X q) (u : Walk L x d)
    (h : v.deg+(cons a (.nil d)).deg+u.deg+(p+1+1)=n)
    (e : v.deg+(q+1-1+u.deg)+(p+1)=n) :
    insertionTerm31 f (nativeStructure31 L) v (.cons a (.nil d)) u h =
      -Slot f v u e ((L.hom d y).d q a) := by
  have h₁ : (cons a (.nil d)).deg+(1+1)=q+1 := by rw [deg_cons,deg_nil]; omega
  rw [← insertionSlot_regrade31 f (nativeStructure31 L) v (.cons a (.nil d)) u h h₁ e,
    nativeStructure31_one a h₁ rfl,rawDiffTransportLM31_apply]
  exact slot_neg31 hf v u e ((L.hom d y).d q a)

theorem insertionNativeMuTwo31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X q) (b : (L.hom t d).X j) (u : Walk L x t)
    (h : v.deg+(cons a (.cons b (.nil t))).deg+u.deg+(p+1+1)=n)
    (e : v.deg+(q+j-1+u.deg)+(p+1)=n) :
    insertionTerm31 f (nativeStructure31 L) v (.cons a (.cons b (.nil t))) u h =
      twist (q-1) (Slot f v u e (L.m rfl a b)) := by
  have h₂ : (cons a (.cons b (.nil t))).deg+(1+1)=q+j := by rw [deg_cons,deg_cons,deg_nil]; omega
  rw [← insertionSlot_regrade31 f (nativeStructure31 L) v (.cons a (.cons b (.nil t))) u h h₂ e,
    nativeStructure31_two a b h₂ rfl,rawDiffTransportLM31_apply]
  exact slot_twist31 hf v u e (q-1) (L.m rfl a b)

theorem endingsNativeMuEmpty31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L x z) (h : v.deg+0+0+(p+1+1)=n) :
    endings (n:=n) f (nativeStructure31 L) v (.nil x) (.nil x) h = 0 := by
  rw [endings_nil,nativeStructure31_nil,slot_zero31 hf]

theorem endingsNativeMuOne31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom x y).X q)
    (h : v.deg+0+(cons a (.nil x)).deg+(p+1+1)=n) (e : v.deg+(q+1-1+0)+(p+1)=n) :
    endings (n:=n) f (nativeStructure31 L) v (.nil y) (.cons a (.nil x)) h =
      -Slot f v (.nil x) e ((L.hom x y).d q a) := by
  rw [endings_cons,nativeStructure31_nil,slot_zero31 hf,zero_add]
  have h₁ : v.deg+(cons a (.nil x)).deg+0+(p+1+1)=n := by omega
  exact insertionNativeMuOne31 hf v a (.nil x) h₁ e

theorem endingsNativeMuMany31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X q) (b : (L.hom t d).X j) (u : Walk L x t)
    (h : v.deg+0+(cons a (.cons b u)).deg+(p+1+1)=n)
    (e₁ : v.deg+(q+1-1+(cons b u).deg)+(p+1)=n)
    (e₂ : v.deg+(q+j-1+u.deg)+(p+1)=n) :
    endings (n:=n) f (nativeStructure31 L) v (.nil y) (.cons a (.cons b u)) h =
      -Slot f v (.cons b u) e₁ ((L.hom d y).d q a) +
        twist (q-1) (Slot f v u e₂ (L.m rfl a b)) := by
  rw [endings_cons,nativeStructure31_nil,slot_zero31 hf,zero_add,endings_cons]
  have h₁ : v.deg+(cons a (.nil d)).deg+(cons b u).deg+(p+1+1)=n := by
    rw [deg_cons,deg_nil]
    rw [deg_cons] at h
    omega
  have h₂ : v.deg+(cons a (.cons b (.nil t))).deg+u.deg+(p+1+1)=n := by
    rw [deg_cons,deg_cons,deg_nil]
    rw [deg_cons,deg_cons] at h
    omega
  exact congrArg₂ (·+·) (insertionNativeMuOne31 hf v a (.cons b u) h₁ e₁)
    ((endings_nativeStructure31_two hf v a b u h₂).trans (insertionNativeMuTwo31 hf v a b u h₂ e₂))

#print axioms insertionNativeMuOne31
#print axioms insertionNativeMuTwo31
#print axioms endingsNativeMuEmpty31
#print axioms endingsNativeMuOne31
#print axioms endingsNativeMuMany31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
