import HigherReconstruction.DiagonalWalkNativeStructureOuterLong31
import HigherReconstruction.DiagonalWalkActualInsertionTerm31

/-! When the original prefix consists of one letter, the outer
dg structure allows exactly the ending consuming the entire tail. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t m : S} {p q j n : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

theorem nativeWalk_append_right_nil31 (u : Walk L x y) : u.append (.nil x) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (Walk.cons a) ih

theorem nativeWalk_append_assoc31 (w : Walk L d z) (v : Walk L y d) (u : Walk L x y) :
    (w.append v).append u=w.append (v.append u) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Walk.cons a) ih

theorem nativeOuterInsertion_middle31 (f : TermsAt L (p+1))
    (v : Walk L d z) {u u' : Walk L y d} (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(1+p+1)=n) (h' : v.deg+u'.deg+w.deg+(1+p+1)=n)
    (e : u=u') :
    insertionTerm31 (nativeStructure31 L) f v u w h =
      insertionTerm31 (nativeStructure31 L) f v u' w h' := by
  subst u'
  rfl

theorem endingsNativeOuterOnePrefix31 (f : TermsAt L (p+1)) (a : (L.hom y z).X q) (w : Walk L x t) :
    ∀ (u : Walk L t y) (h : (cons a (.nil y)).deg+u.deg+w.deg+(1+p+1)=n),
      endings (nativeStructure31 L) f (.cons a (.nil y)) u w h =
        insertionTerm31 (nativeStructure31 L) f (.cons a (.nil y)) (u.append w) (.nil x)
          (by rw [deg_append,deg_nil];omega) := by
  induction w with
  | nil =>
      intro u h
      exact nativeOuterInsertion_middle31 f (.cons a (.nil y)) (.nil x) h _
        (nativeWalk_append_right_nil31 u).symm
  | cons b w ih =>
      intro u h
      let u' := u.append (.cons b (.nil _))
      have he : (cons a (.nil y)).deg+u'.deg+w.deg+(1+p+1)=n := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have e : u'.append w=u.append (.cons b w) :=
        nativeWalk_append_assoc31 u (.cons b (.nil _)) w
      rw [endings_cons,nativeMuSlot_oneBoth31,zero_add]
      exact (ih u' he).trans (nativeOuterInsertion_middle31 f (.cons a (.nil y)) (.nil x) _ _ e)

theorem nativeOuterTwist_zero31 {G : Type*} [AddCommGroup G] (s : ℤ) : twist s (0 : G)=0 := by
  simp [twist]

theorem beginningsNativeOuterOnePrefix31 (f : TermsAt L (p+1)) (a : (L.hom y z).X q) (u : Walk L x y)
    (h : (cons a (.nil y)).deg+u.deg+(1+p+1)=n) :
    beginnings (nativeStructure31 L) f (.cons a (.nil y)) u h =
      insertionTerm31 (nativeStructure31 L) f (.cons a (.nil y)) u (.nil x)
        (by rw [deg_nil];omega) := by
  cases u with
  | nil => rfl
  | cons b u =>
      rw [beginnings_cons]
      have hz := beginningsNativeOuterLong31 (n:=n) f a b u (.nil _) (by
        rw [deg_cons,deg_cons,deg_nil]
        rw [deg_cons,deg_nil,deg_cons] at h
        omega)
      rw [hz,nativeOuterTwist_zero31,add_zero]
      exact endingsNativeOuterOnePrefix31 f a (.cons b u) (.nil _) _

theorem insertionNativeOuterLeft31 (f : TermsAt L (p+1)) (a : (L.hom y z).X q) (u : Walk L x y)
    (h : (cons a (.nil y)).deg+u.deg+0+(1+p+1)=n) (e : q+(u.deg+(p+1))=n) :
    insertionTerm31 (nativeStructure31 L) f (.cons a (.nil y)) u (.nil x) h =
      twist (q-1) (L.m e a (f u rfl)) := by
  subst n
  exact nativeMuSlot_binaryLeft31 a (f u rfl) _ rfl

#print axioms nativeWalk_append_right_nil31
#print axioms nativeWalk_append_assoc31
#print axioms nativeOuterInsertion_middle31
#print axioms endingsNativeOuterOnePrefix31
#print axioms beginningsNativeOuterOnePrefix31
#print axioms insertionNativeOuterLeft31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
