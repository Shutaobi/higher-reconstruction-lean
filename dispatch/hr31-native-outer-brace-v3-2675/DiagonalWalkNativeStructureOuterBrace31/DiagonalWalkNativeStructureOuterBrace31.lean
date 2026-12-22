import HigherReconstruction.DiagonalWalkNativeStructureOuterEmpty31
import HigherReconstruction.DiagonalWalkNativeStructureInnerSigned31

/-! Literal multiplication at the first and last original letters, and
the original output differential, are all terms of the opposite brace. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z : S} {p q n : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000

theorem nativeOuterFront31 (f : TermsAt L (p+1)) (a : (L.hom y z).X q) (u : Walk L x y)
    (h : (cons a u).deg+(p+1)+1=n) :
    twist (p*(q-1)) (beginnings (nativeStructure31 L) f (.cons a (.nil y)) u
      (by rw [deg_cons,deg_nil];rw [deg_cons] at h;omega)) =
        front f (.cons a u) h := by
  have ha : (cons a (.nil y)).deg+u.deg+(1+p+1)=n := by rw [deg_cons,deg_nil];rw [deg_cons] at h;omega
  have e : q+(u.deg+(p+1))=n := by rw [deg_cons] at h;omega
  let P := L.m e a (f u rfl)
  have hb : beginnings (nativeStructure31 L) f (.cons a (.nil y)) u ha = twist (q-1) P :=
    (beginningsNativeOuterOnePrefix31 f a u ha).trans (insertionNativeOuterLeft31 f a u _ e)
  have hs : p*(q-1)+(q-1)=(p+1)*(q-1) := by ring
  calc
    _ = twist (p*(q-1)) (twist (q-1) P) := congrArg (twist (p*(q-1))) hb
    _ = twist ((p+1)*(q-1)) P := by rw [nativeTwist_comp31,hs]
    _ = _ := rfl

theorem braceNativeOuter31 (f : TermsAt L (p+1)) (w : Walk L x y)
    (h : w.deg+(1+p+1)=n) :
    brace (nativeStructure31 L) f w h =
      -nativeOuterOutput31 f w (by omega) + front f w (by omega) +
        scanLast31 f (.nil y) w (by rw [deg_nil];omega) := by
  cases w with
  | nil =>
      have hE : (nil (L:=L) x).deg+(nil (L:=L) x).deg+(nil (L:=L) x).deg+(1+p+1)=n := by
        simp only [deg_nil,zero_add] at h ⊢
        exact h
      change endings (nativeStructure31 L) f (.nil x) (.nil x) (.nil x) hE=_
      rw [endingsNativeOuterEmptyPrefix31,front_nil,add_zero]
      exact congrArg₂ (·+·)
        (congrArg Neg.neg (nativeOuterOutput_congr31 f _ _ (append_nil (nil (L:=L) x)))) rfl
  | @cons y' y i a w =>
      let W := cons (L:=L) a w
      have hd : W.deg+(p+1)+1=n := by dsimp only [W];omega
      have hl : (nil (L:=L) y).deg+W.deg+(p+1)+1=n := by rw [deg_nil,zero_add];exact hd
      have hi : (cons a (.nil y')).deg+w.deg+(1+p+1)=n := by
        rw [deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      change beginnings (nativeStructure31 L) f (.nil y) (.cons a w) _=_
      rw [beginnings_cons,endingsNativeOuterEmptyPrefix31]
      change (-nativeOuterOutput31 f W hd+scanLast31 f (.nil y) W hl)+
        twist (p*(i-1)) (beginnings (nativeStructure31 L) f (.cons a (.nil y')) w hi)=_
      rw [nativeOuterFront31 f a w hd]
      abel

#print axioms nativeOuterFront31
#print axioms braceNativeOuter31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
