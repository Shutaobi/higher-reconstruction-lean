import HigherReconstruction.DiagonalWalkNativeHochArityGauge31

/-! Lowen (9) in the standard d/m convention. The sign comes from
unsuspended input degree, not a cochain sign that changes the unit. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d x₀ : S} {p q j n : ℤ}
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 153000

def nativeOrdinaryLowenB31 (L : Table.{u,v,w} k S) : TermsAt L (1+1) :=
  fun w h => -nativeHochArityGauge31 (nativeStructure31 L) w h

theorem nativeOrdinaryLowenB_nil31 (x : S)
    (h : (nil (L:=L) x).deg+(1+1)=n) : nativeOrdinaryLowenB31 L (.nil x) h=0 := by
  change -twist (1+1-(nativeHochWalkLength31 (nil (L:=L) x) : ℤ))
    (nativeStructure31 L (.nil x) h)=0
  rw [nativeStructure31_nil]
  simp [twist]

theorem nativeOrdinaryLowenB_one31 (a : (L.hom x y).X p)
    (h : (cons a (.nil x)).deg+(1+1)=n) (e : p+1=n) :
    nativeOrdinaryLowenB31 L (.cons a (.nil x)) h =
      rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d p a) := by
  let V := rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d p a)
  change -twist (1 : ℤ) (nativeStructure31 L (.cons a (.nil x)) h)=V
  rw [nativeStructure31_one a h e]
  change -twist (1:ℤ) V=V
  simp [twist]

theorem nativeOrdinaryLowenB_two31 (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (h : (cons a (.cons b (.nil x))).deg+(1+1)=n) (e : p+q=n) :
    nativeOrdinaryLowenB31 L (.cons a (.cons b (.nil x))) h =
      rawDiffTransportLM31 (L.hom x z) e (twist p (L.m rfl a b)) := by
  let m := L.m (rfl : p+q=p+q) a b
  let T := rawDiffTransportLM31 (L.hom x z) e
  have hs : (p-1)+1=p := by omega
  have ht : twist p m= -twist (p-1) m :=
    (congrArg (fun q : ℤ => twist q m) hs).symm.trans (twist_succ (p-1) m)
  change -twist (0:ℤ) (nativeStructure31 L (.cons a (.cons b (.nil x))) h)=T (twist p m)
  rw [nativeStructure31_two a b h e]
  change -twist (0:ℤ) (T (twist (p-1) m))=T (twist p m)
  calc
    _ = -T (twist (p-1) m) := rfl
    _ = T (-twist (p-1) m) := (map_neg T _).symm
    _ = _ := congrArg T ht.symm

theorem nativeOrdinaryLowenB_higher31 (a : (L.hom d z).X p) (b : (L.hom y d).X q)
    (c : (L.hom x y).X j) (w : Walk L x₀ x)
    (h : (cons a (.cons b (.cons c w))).deg+(1+1)=n) :
    nativeOrdinaryLowenB31 L (.cons a (.cons b (.cons c w))) h=0 := by
  change -twist (1+1-(nativeHochWalkLength31 (.cons a (.cons b (.cons c w))) : ℤ))
    (nativeStructure31 L (.cons a (.cons b (.cons c w))) h)=0
  rw [nativeStructure31_higher]
  simp [twist]

#print axioms nativeOrdinaryLowenB_nil31
#print axioms nativeOrdinaryLowenB_one31
#print axioms nativeOrdinaryLowenB_two31
#print axioms nativeOrdinaryLowenB_higher31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
