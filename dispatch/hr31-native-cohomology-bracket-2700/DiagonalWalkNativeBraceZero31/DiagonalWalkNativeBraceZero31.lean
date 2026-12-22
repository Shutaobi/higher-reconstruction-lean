import HigherReconstruction.DiagonalWalkNativeStructureInnerSupport31

/-! Zero insertion on the actual complete signed words, without
using a hypothetical bilinear operation on Hochschild classes. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {p q r n : ℤ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000

def nativeZeroTerms31 : TermsAt L r := fun _ _ => 0

def NativeZeroInsert31 (f : TermsAt L (p+1)) (g : TermsAt L (q+1)) : Prop :=
  ∀ {x y z d : S} {n : ℤ} (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n),
    insertionTerm31 f g v u w h=0

theorem endingsNativeZero31 {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
    (hz : NativeZeroInsert31 f g) (v : Walk L d z) (w : Walk L x y) :
    ∀ (u : Walk L y d) (h : v.deg+u.deg+w.deg+(p+q+1)=n), endings f g v u w h=0 := by
  induction w with
  | nil =>
      intro u h
      exact hz v u (.nil x) h
  | cons a w ih =>
      intro u h
      rw [endings_cons]
      change insertionTerm31 f g v u (.cons a w) h + endings f g v _ w _=0
      rw [hz,ih,add_zero]

theorem beginningsNativeZero31 {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
    (hz : NativeZeroInsert31 f g) (w : Walk L x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+w.deg+(p+q+1)=n), beginnings f g v w h=0 := by
  induction w with
  | nil =>
      intro z v h
      rw [beginnings_nil,endingsNativeZero31 hz]
  | cons a w ih =>
      intro z v h
      rw [beginnings_cons,endingsNativeZero31 hz,ih]
      simp [twist]

theorem braceNativeZero31 {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
    (hz : NativeZeroInsert31 f g) (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    brace f g w h=0 :=
  beginningsNativeZero31 hz w (.nil y) (by rw [deg_nil,zero_add];exact h)

theorem nativeZeroInsert_left31 (g : TermsAt L (q+1)) :
    NativeZeroInsert31 (nativeZeroTerms31 (L:=L) (r:=p+1)) g :=
  fun _ _ _ _ => rfl

theorem nativeZeroInsert_right31 {f : TermsAt L (p+1)} (hf : Multilinear f) :
    NativeZeroInsert31 f (nativeZeroTerms31 (L:=L) (r:=q+1)) := by
  intro x y z d n v u w h
  exact slot_zero31 hf v w _

theorem commutatorNativeZeroLeft31 {g : TermsAt L (q+1)} (hg : Multilinear g)
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator (p:=p) (q:=q) (nativeZeroTerms31 (L:=L) (r:=p+1)) g w h=0 := by
  unfold commutator
  rw [braceNativeZero31 (nativeZeroInsert_left31 g),braceNativeZero31 (nativeZeroInsert_right31 hg)]
  simp [twist]

theorem commutatorNativeZeroRight31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator (p:=p) (q:=q) f (nativeZeroTerms31 (L:=L) (r:=q+1)) w h=0 := by
  unfold commutator
  rw [braceNativeZero31 (nativeZeroInsert_right31 hf),braceNativeZero31 (nativeZeroInsert_left31 f)]
  simp [twist]

#print axioms endingsNativeZero31
#print axioms beginningsNativeZero31
#print axioms braceNativeZero31
#print axioms commutatorNativeZeroLeft31
#print axioms commutatorNativeZeroRight31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
