import HigherReconstruction.DiagonalWalkNativeStructureInnerSigned31

/-! Addition of the original (untruncated) signed brace is obtained
from addition at the actual insertion slot. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {p q r n : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

def nativeTermsAdd31 (f g : TermsAt L r) : TermsAt L r := fun w h => f w h+g w h

def NativeInsertSum31 (f f₁ f₂ : TermsAt L (p+1)) (g g₁ g₂ : TermsAt L (q+1)) : Prop :=
  ∀ {x y z d : S} {n : ℤ} (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n),
    insertionTerm31 f g v u w h=
      insertionTerm31 f₁ g₁ v u w h+insertionTerm31 f₂ g₂ v u w h

theorem endingsNativeSum31 {f f₁ f₂ : TermsAt L (p+1)} {g g₁ g₂ : TermsAt L (q+1)}
    (H : NativeInsertSum31 f f₁ f₂ g g₁ g₂) (v : Walk L d z) (w : Walk L x y) :
    ∀ (u : Walk L y d) (h : v.deg+u.deg+w.deg+(p+q+1)=n),
      endings f g v u w h=endings f₁ g₁ v u w h+endings f₂ g₂ v u w h := by
  induction w with
  | nil =>
      intro u h
      exact H v u (.nil x) h
  | cons a w ih =>
      intro u h
      let u' := u.append (.cons a (.nil _))
      have h' : v.deg+u'.deg+w.deg+(p+q+1)=n := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      let A := insertionTerm31 f₁ g₁ v u (.cons a w) h
      let B := insertionTerm31 f₂ g₂ v u (.cons a w) h
      let C := endings f₁ g₁ v u' w h'
      let D := endings f₂ g₂ v u' w h'
      calc
        _ = (A+B)+(C+D) :=
          (endings_cons f g v u a w h).trans (congrArg₂ (·+·) (H v u (.cons a w) h) (ih u' h'))
        _ = (A+C)+(B+D) := by abel
        _ = _ := congrArg₂ (·+·) (endings_cons f₁ g₁ v u a w h).symm
          (endings_cons f₂ g₂ v u a w h).symm

theorem beginningsNativeSum31 {f f₁ f₂ : TermsAt L (p+1)} {g g₁ g₂ : TermsAt L (q+1)}
    (H : NativeInsertSum31 f f₁ f₂ g g₁ g₂) (w : Walk L x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+w.deg+(p+q+1)=n),
      beginnings f g v w h=beginnings f₁ g₁ v w h+beginnings f₂ g₂ v w h := by
  induction w with
  | nil =>
      intro z v h
      have hn : v.deg+(nil (L:=L) x).deg+(nil (L:=L) x).deg+(p+q+1)=n := by
        simpa only [deg_nil,add_zero] using h
      exact endingsNativeSum31 H v (.nil x) (.nil x) hn
  | @cons t y j a w ih =>
      intro z v h
      let v' := v.append (.cons a (.nil t))
      have h₀ : v.deg+0+(cons a w).deg+(p+q+1)=n := by omega
      have h' : v'.deg+w.deg+(p+q+1)=n := by
        dsimp [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      let s := q*(j-1)
      let A := endings f₁ g₁ v (.nil y) (.cons a w) h₀
      let B := endings f₂ g₂ v (.nil y) (.cons a w) h₀
      let C := beginnings f₁ g₁ v' w h'
      let D := beginnings f₂ g₂ v' w h'
      calc
        _ = (A+B)+twist s (C+D) :=
          (beginnings_cons f g v a w h).trans (congrArg₂ (·+·)
            (endingsNativeSum31 H v (.cons a w) (.nil y) h₀) (congrArg (twist s) (ih v' h')))
        _ = (A+twist s C)+(B+twist s D) := by rw [nativeTwist_add31];abel
        _ = _ := congrArg₂ (·+·) (beginnings_cons f₁ g₁ v a w h).symm
          (beginnings_cons f₂ g₂ v a w h).symm

theorem braceNativeSum31 {f f₁ f₂ : TermsAt L (p+1)} {g g₁ g₂ : TermsAt L (q+1)}
    (H : NativeInsertSum31 f f₁ f₂ g g₁ g₂) (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    brace f g w h=brace f₁ g₁ w h+brace f₂ g₂ w h :=
  beginningsNativeSum31 H w (.nil y) (by rw [deg_nil,zero_add];exact h)

theorem nativeInsertSumLeft31 (f g : TermsAt L (p+1)) (u : TermsAt L (q+1)) :
    NativeInsertSum31 (nativeTermsAdd31 f g) f g u u u :=
  fun _ _ _ _ => rfl

theorem nativeInsertSumRight31 {f : TermsAt L (p+1)} (hf : Multilinear f) (u v : TermsAt L (q+1)) :
    NativeInsertSum31 f f f (nativeTermsAdd31 u v) u v := by
  intro x y z d n a b c h
  have e : a.deg+(b.deg+(q+1)-1+c.deg)+(p+1)=n := by omega
  obtain ⟨T,hT⟩ := hf (p:=b.deg+(q+1)) (n:=n) a c e
  change Slot f a c e (u b rfl+v b rfl)=Slot f a c e (u b rfl)+Slot f a c e (v b rfl)
  rw [hT,hT,hT,map_add]

theorem commutatorNativeAddLeft31 {f g : TermsAt L (p+1)} {a : TermsAt L (q+1)}
    (ha : Multilinear a) (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator (nativeTermsAdd31 f g) a w h =
      commutator f a w h + commutator g a w h := by
  unfold commutator
  rw [braceNativeSum31 (nativeInsertSumLeft31 f g a),
      braceNativeSum31 (nativeInsertSumRight31 ha f g),nativeTwist_add31]
  abel

theorem commutatorNativeAddRight31 {f : TermsAt L (p+1)} {g a : TermsAt L (q+1)}
    (hf : Multilinear f) (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator f (nativeTermsAdd31 g a) w h =
      commutator f g w h + commutator f a w h := by
  unfold commutator
  rw [braceNativeSum31 (nativeInsertSumRight31 hf g a),
      braceNativeSum31 (nativeInsertSumLeft31 g a f),nativeTwist_add31]
  abel

#print axioms endingsNativeSum31
#print axioms beginningsNativeSum31
#print axioms braceNativeSum31
#print axioms nativeInsertSumLeft31
#print axioms nativeInsertSumRight31
#print axioms commutatorNativeAddLeft31
#print axioms commutatorNativeAddRight31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
