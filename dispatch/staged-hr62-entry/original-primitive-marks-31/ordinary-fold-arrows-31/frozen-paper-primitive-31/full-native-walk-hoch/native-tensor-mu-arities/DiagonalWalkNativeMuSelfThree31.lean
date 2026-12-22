import HigherReconstruction.DiagonalWalkNativeMuSelfTwo31

/-! The native arity-three self-brace is the same signed associativity
identity of the actual homogeneous composition. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p q j n : ℤ}
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 155000

theorem scanLast31_three_general (f : TermsAt L 2) (a : (L.hom d z).X p)
    (b : (L.hom y d).X q) (c : (L.hom x y).X j)
    (h : (nil (L:=L) z).deg+(cons a (.cons b (.cons c (.nil x)))).deg+2+1=n) :
    scanLast31 f (.nil z) (.cons a (.cons b (.cons c (.nil x)))) h =
      finalFace f (.cons a (.cons b (.nil y))) c (by simp only [deg_cons,deg_nil] at h ⊢;omega) := by
  rw [scanLast31_cons,lastStep31_cons,zero_add,scanLast31_cons,lastStep31_cons,zero_add]
  exact scanLast31_one f (.cons a (.cons b (.nil y))) c _

theorem nativeStructure_selfBrace_three31 (a : (L.hom d z).X p)
    (b : (L.hom y d).X q) (c : (L.hom x y).X j)
    (h : (cons a (.cons b (.cons c (.nil x)))).deg+(1+1+1)=n) :
    brace (nativeStructure31 L) (nativeStructure31 L) (.cons a (.cons b (.cons c (.nil x)))) h=0 := by
  have eq : p+q+j=n := by simp only [deg_cons,deg_nil] at h;omega
  cases eq
  let f := nativeStructure31 L
  let w := cons (L:=L) a (.cons b (.cons c (.nil x)))
  let A := L.m (show p+(q+j)=p+q+j by omega) a (L.m rfl b c)
  let B := L.m (rfl : (p+q)+j=p+q+j) (L.m rfl a b) c
  have hw : w.deg+(1+1)+1=p+q+j := by
    dsimp only [w]
    simp only [deg_cons,deg_nil]
    omega
  have hD : nativeOuterOutput31 f w hw=0 := by
    unfold nativeOuterOutput31
    change rawDiffTransportLM31 (L.hom x z) hw
      ((L.hom x z).d (w.deg+(1+1)) (nativeStructure31 L w rfl))=0
    rw [nativeStructure31_higher a b c (.nil x),map_zero,map_zero]
  have hFront : front f w hw=twist (q-1) A := by
    let u := cons (L:=L) b (.cons c (.nil x))
    have hu : u.deg+(1+1)=q+j := by dsimp only [u];simp only [deg_cons,deg_nil];omega
    have hCoeff : f u hu=twist (q-1) (L.m rfl b c) := nativeStructure31_two b c hu rfl
    have he : ((1+1)*(p-1) : ℤ)%2=0 := by change (2*(p-1))%2=0;omega
    change front f (cons a u) hw=_
    rw [frontWithDegree31 f a u hw hu (by omega),hCoeff,twist,if_pos he,twist_map]
  have hLast : scanLast31 f (.nil z) w (by rw [deg_nil,zero_add];exact hw)= -twist (q-1) B := by
    let v := cons (L:=L) a (.cons b (.nil y))
    have hv : v.deg+(1+1)=p+q := by dsimp only [v];simp only [deg_cons,deg_nil];omega
    have hCoeff : f v hv=twist (p-1) (L.m rfl a b) := nativeStructure31_two a b hv rfl
    have hf : v.deg+(j-1+0)+(1+1)+1=p+q+j := by omega
    have he : (p+q+(p-1))%2=(q-1)%2 := by omega
    let C := (L.m (rfl : (p+q)+j=p+q+j)).flip c
    calc
      _ = finalFace f v c hf := scanLast31_three_general f a b c _
      _ = -twist (p+q) (L.m (rfl : (p+q)+j=p+q+j) (f v hv) c) := finalWithDegree31 f v c hf hv rfl
      _ = -twist (p+q) (C (twist (p-1) (L.m rfl a b))) := by rw [hCoeff];rfl
      _ = -twist (p+q) (twist (p-1) B) := congrArg (fun u => -twist (p+q) u) (twist_map C _ _)
      _ = _ := by rw [nativeTwist_comp31];unfold twist;rw [he]
  have hab : B=A := L.assoc rfl rfl a b c
  calc
    _ = -nativeOuterOutput31 f w hw+front f w hw+
          scanLast31 f (.nil z) w (by rw [deg_nil,zero_add];exact hw) :=
      braceNativeOuter31 f w hw
    _ = -0+twist (q-1) A+(-twist (q-1) B) := by rw [hD,hFront,hLast]
    _ = _ := by rw [hab,neg_zero,zero_add,add_neg_cancel]

#print axioms scanLast31_three_general
#print axioms nativeStructure_selfBrace_three31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
