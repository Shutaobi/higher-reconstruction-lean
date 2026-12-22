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
        dsimp only [u']
        simp only [deg_append,deg_cons,deg_nil]
        simp only [deg_cons,deg_nil] at h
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
  | @cons y' t' i b u =>
      rw [beginnings_cons]
      let P := (cons (L:=L) a (.nil y)).append (.cons b (.nil y'))
      have hp : P.deg+u.deg+(1+p+1)=n := by
        dsimp only [P]
        simp only [deg_append,deg_cons,deg_nil]
        simp only [deg_cons,deg_nil] at h
        omega
      have hl : (cons a (.cons b (.nil y'))).deg+u.deg+(1+p+1)=n := hp
      have hz : beginnings (nativeStructure31 L) f P u hp=0 := by
        change beginnings (nativeStructure31 L) f (.cons a (.cons b (.nil y'))) u hl=0
        exact beginningsNativeOuterLong31 (n:=n) f a b u (.nil y') hl
      change endings (nativeStructure31 L) f (.cons a (.nil y)) (.nil y) (.cons b u) _+
        twist (p*(i-1)) (beginnings (nativeStructure31 L) f P u hp)=_
      rw [hz,nativeOuterTwist_zero31,add_zero]
      exact endingsNativeOuterOnePrefix31 f a (.cons b u) (.nil _) _

theorem insertionNativeOuterLeft31 (f : TermsAt L (p+1)) (a : (L.hom y z).X q) (u : Walk L x y)
    (h : (cons a (.nil y)).deg+u.deg+0+(1+p+1)=n) (e : q+(u.deg+(p+1))=n) :
    insertionTerm31 (nativeStructure31 L) f (.cons a (.nil y)) u (.nil x) h =
      twist (q-1) (L.m e a (f u rfl)) := by
  let j := u.deg+(p+1)
  have hs : (cons a (.nil y)).deg+(j-1+0)+(1+1)=n := by dsimp [j];omega
  change Slot (nativeStructure31 L) (.cons a (.nil y)) (.nil x) hs (f u rfl)=_
  calc
    _ = rawDiffTransportLM31 (L.hom x z) e (twist (q-1) (L.m rfl a (f u rfl))) :=
      nativeMuSlot_binaryLeft31 a (f u rfl) hs e
    _ = _ := by
      subst n
      exact rawDiffTransportLM31_apply (L.hom x z) rfl _

#print axioms nativeWalk_append_right_nil31
#print axioms nativeWalk_append_assoc31
#print axioms nativeOuterInsertion_middle31
#print axioms endingsNativeOuterOnePrefix31
#print axioms beginningsNativeOuterOnePrefix31
#print axioms insertionNativeOuterLeft31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
