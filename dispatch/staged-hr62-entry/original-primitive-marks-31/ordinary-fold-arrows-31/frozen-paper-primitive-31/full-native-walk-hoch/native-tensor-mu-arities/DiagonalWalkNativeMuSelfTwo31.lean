import HigherReconstruction.DiagonalWalkNativeMuSelfLow31
import HigherReconstruction.DiagonalWalkFiniteMatrixOuterFaces31

/-! The native self-brace at arity two is exactly the signed dg
Leibniz identity on the same Hom complexes, with no division by 2. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z : S} {p q n : ℤ}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 154000

theorem scanLast31_two_general (f : TermsAt L 2) (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (h : (nil (L:=L) z).deg+(cons a (.cons b (.nil x))).deg+2+1=n) :
    scanLast31 f (.nil z) (.cons a (.cons b (.nil x))) h =
      finalFace f (.cons a (.nil y)) b (by simp only [deg_cons,deg_nil] at h ⊢;omega) := by
  rw [scanLast31_cons,lastStep31_cons,zero_add]
  exact scanLast31_one f (.cons a (.nil y)) b _

theorem nativeStructure_selfBrace_two31 (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (h : (cons a (.cons b (.nil x))).deg+(1+1+1)=n) :
    brace (nativeStructure31 L) (nativeStructure31 L) (.cons a (.cons b (.nil x))) h=0 := by
  have eq : p+q+1=n := by simp only [deg_cons,deg_nil] at h;omega
  cases eq
  let f := nativeStructure31 L
  let w := cons (L:=L) a (.cons b (.nil x))
  let C := L.m (rfl : p+q=p+q) a b
  let A := L.m (show (p+1)+q=p+q+1 by omega) ((L.hom y z).d p a) b
  let B := L.m (show p+(q+1)=p+q+1 by omega) a ((L.hom x y).d q b)
  have hn : w.deg+(1+1)=p+q := by dsimp only [w];simp only [deg_cons,deg_nil];omega
  have hw : w.deg+(1+1)+1=p+q+1 := congrArg (·+1) hn
  have hD : nativeOuterOutput31 f w hw=twist (p-1) ((L.hom x z).d (p+q) C) := by
    rw [nativeOuterOutput_regrade31 f w hn hw]
    change (L.hom x z).d (p+q) (f w hn)=_
    have hW : f w hn=twist (p-1) C := nativeStructure31_two a b hn rfl
    rw [hW,twist_map]
  have hFront : front f w hw= -B := by
    have hB : (cons b (.nil x)).deg+(1+1)=q+1 := by rw [deg_cons,deg_nil];omega
    have hCoeff : f (cons b (.nil x)) hB= -(L.hom x y).d q b := nativeStructure31_one b hB rfl
    have he : ((1+1)*(p-1) : ℤ)%2=0 := by
      change (2*(p-1))%2=0
      omega
    change front f (cons a (.cons b (.nil x))) hw=_
    rw [frontWithDegree31 f a (.cons b (.nil x)) hw hB (by omega),hCoeff,map_neg,twist,if_pos he]
  have hLast : scanLast31 f (.nil z) w (by rw [deg_nil,zero_add];exact hw)=twist (p+1) A := by
    let u := cons (L:=L) a (.nil y)
    have hA : u.deg+(1+1)=p+1 := by dsimp only [u];rw [deg_cons,deg_nil];omega
    have hCoeff : f u hA= -(L.hom y z).d p a := nativeStructure31_one a hA rfl
    have hface : u.deg+(q-1+0)+(1+1)+1=p+q+1 := by omega
    calc
      _ = finalFace f u b hface := scanLast31_two_general f a b _
      _ = -twist (p+1) (L.m (show (p+1)+q=p+q+1 by omega) (f u hA) b) :=
        finalWithDegree31 f u b hface hA (by omega)
      _ = _ := by rw [hCoeff,map_neg,LinearMap.neg_apply,nativeTwist_neg31,neg_neg]
  have hd : (L.hom x z).d (p+q) C=A+twist p B := L.leibniz rfl a b
  have hOdd : twist (p-1+p) B= -B := by
    have e : (p-1+p)%2≠0 := by omega
    rw [twist,if_neg e]
  have hSame : twist (p+1) A=twist (p-1) A := by
    have e : (p+1)%2=(p-1)%2 := by omega
    unfold twist
    rw [e]
  calc
    _ = -nativeOuterOutput31 f w hw+front f w hw+
          scanLast31 f (.nil z) w (by rw [deg_nil,zero_add];exact hw) :=
      braceNativeOuter31 f w hw
    _ = -twist (p-1) ((L.hom x z).d (p+q) C)+(-B)+twist (p+1) A := by rw [hD,hFront,hLast]
    _ = 0 := by
      rw [hd,nativeTwist_add31,nativeTwist_comp31,hOdd,hSame]
      abel

#print axioms scanLast31_two_general
#print axioms nativeStructure_selfBrace_two31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
