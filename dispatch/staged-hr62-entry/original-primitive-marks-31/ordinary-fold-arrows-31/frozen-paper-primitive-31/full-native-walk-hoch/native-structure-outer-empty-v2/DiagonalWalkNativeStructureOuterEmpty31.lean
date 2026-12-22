import HigherReconstruction.DiagonalWalkNativeStructureOuterPrefix31
import HigherReconstruction.DiagonalWalkScanLast31

/-! At an empty outer prefix, the full ending sum is the original
negative output differential and the actual last multiplication. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {p q n : ℤ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 155000

def nativeOuterOutput31 (f : TermsAt L (p+1)) (u : Walk L x y)
    (h : u.deg+(p+1)+1=n) : (L.hom x y).X n :=
  rawDiffTransportLM31 (L.hom x y) h ((L.hom x y).d _ (f u rfl))

theorem nativeOuterOutput_congr31 (f : TermsAt L (p+1)) {u u' : Walk L x y}
    (h : u.deg+(p+1)+1=n) (h' : u'.deg+(p+1)+1=n) (e : u=u') :
    nativeOuterOutput31 f u h=nativeOuterOutput31 f u' h' := by
  subst u'
  rfl

theorem nativeOuterLastSlot_nil31 (f : TermsAt L (p+1)) (u : Walk L y z)
    (a : (L.hom x y).X q) (h : u.deg+(q-1+0)+(p+1)+1=n) :
    Slot (nativeStructure31 L) (.nil z) (.cons a (.nil x))
      (by simp only [deg_nil,deg_cons];omega) (f u rfl) =
        finalFace f u a h := by
  let s := u.deg+(p+1)
  have e : s+q=n := by dsimp [s];omega
  let V := L.m e (f u rfl) a
  have hB : 0+(s-1+(cons a (.nil x)).deg)+(1+1)=n := by rw [deg_cons,deg_nil];dsimp [s];omega
  have hV : Slot (nativeStructure31 L) (.nil z) (.cons a (.nil x)) hB (f u rfl) =
      twist (s-1) V := by
    dsimp only [V]
    cases e
    exact nativeMuSlot_binaryRight31 (f u rfl) a hB rfl
  have se : s=(s-1)+1 := by omega
  have hS : twist s V=-twist (s-1) V :=
    (congrArg (fun a : ℤ => twist a V) se).trans (twist_succ (s-1) V)
  calc
    _ = twist (s-1) V := hV
    _ = -twist s V := by simpa only [neg_neg] using (congrArg Neg.neg hS).symm
    _ = _ := rfl

theorem nativeOuterLastSlot31 (f : TermsAt L (p+1)) (u : Walk L y z)
    (a : (L.hom d y).X q) (w : Walk L x d)
    (h : u.deg+(q-1+w.deg)+(p+1)+1=n) :
    Slot (nativeStructure31 L) (.nil z) (.cons a w)
      (by simp only [deg_nil,deg_cons];omega) (f u rfl) =
        lastStep31 f u a w h := by
  cases w with
  | nil => exact nativeOuterLastSlot_nil31 f u a h
  | cons b w => exact nativeMuSlot_suffixTwo31 (f u rfl) a b w _

theorem endingsNativeOuterEmptyPrefix31 (f : TermsAt L (p+1)) (w : Walk L x y) :
    ∀ {z : S} (u : Walk L y z) (h : 0+u.deg+w.deg+(1+p+1)=n),
      endings (nativeStructure31 L) f (.nil z) u w h =
        -nativeOuterOutput31 f (u.append w) (by rw [deg_append];omega) +
          scanLast31 f u w (by omega) := by
  induction w with
  | nil =>
      intro z u h
      let s := u.deg+(p+1)
      have e : s+1=n := by
        change u.deg+(p+1)+1=n
        simp only [deg_nil] at h
        omega
      have hO : (u.append (.nil x)).deg+(p+1)+1=n := by rw [nativeWalk_append_right_nil31];exact e
      have hS : 0+(s-1+0)+(1+1)=n := by omega
      have hd : nativeOuterOutput31 f u e=nativeOuterOutput31 f (u.append (.nil x)) hO :=
        nativeOuterOutput_congr31 f e hO (nativeWalk_append_right_nil31 u).symm
      calc
        _ = Slot (nativeStructure31 L) (.nil z) (.nil x) hS (f u rfl) := rfl
        _ = rawDiffTransportLM31 (L.hom x z) e (-(L.hom x z).d s (f u rfl)) :=
          nativeMuSlot_unary31 (f u rfl) hS e
        _ = -nativeOuterOutput31 f u e := map_neg _ _
        _ = _ := (congrArg Neg.neg hd).trans (add_zero _).symm
  | @cons d y j a w ih =>
      intro z u h
      let u' := u.append (.cons a (.nil d))
      have hA : u.deg+(j-1+w.deg)+(p+1)+1=n := by rw [deg_cons] at h;omega
      have hW : u'.deg+w.deg+(p+1)+1=n := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
        omega
      have hZ : 0+u'.deg+w.deg+(1+p+1)=n := by omega
      have hO : (u'.append w).deg+(p+1)+1=n := by rw [deg_append];exact hW
      have hO' : (u.append (.cons a w)).deg+(p+1)+1=n := by rw [deg_append,deg_cons];exact hA
      have u_eq : u'.append w=u.append (.cons a w) :=
        nativeWalk_append_assoc31 u (.cons a (.nil d)) w
      let O := nativeOuterOutput31 f (u.append (.cons a w)) hO'
      let W := lastStep31 f u a w hA
      let R := scanLast31 f u' w hW
      have hh : nativeOuterOutput31 f (u'.append w) hO=O :=
        nativeOuterOutput_congr31 f hO hO' u_eq
      have ha : Slot (nativeStructure31 L) (.nil z) (.cons a w)
          (by simp only [deg_nil,deg_cons];omega) (f u rfl)=W :=
        nativeOuterLastSlot31 f u a w hA
      have hc : endings (nativeStructure31 L) f (.nil z) u' w hZ = -O+R := by
        rw [ih u' hZ,hh]
      calc
        _ = W+(-O+R) :=
          (endings_cons (nativeStructure31 L) f (.nil z) u a w h).trans (congrArg₂ (·+·) ha hc)
        _ = -O+(W+R) := by abel
        _ = _ := congrArg (fun s => -O+s) (scanLast31_cons f u a w hA).symm

#print axioms nativeOuterOutput_congr31
#print axioms nativeOuterLastSlot_nil31
#print axioms nativeOuterLastSlot31
#print axioms endingsNativeOuterEmptyPrefix31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
