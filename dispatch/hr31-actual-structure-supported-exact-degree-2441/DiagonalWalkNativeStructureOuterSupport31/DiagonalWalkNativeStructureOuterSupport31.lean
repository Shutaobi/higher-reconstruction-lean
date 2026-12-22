import HigherReconstruction.DiagonalWalkNativeStructureCochain31

/-! Actual support and the unary/binary readbacks for the opposite
brace, with the native dg structure as the outer cochain. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t m : S} {q j l n : ℤ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

theorem nativeMuSlot_prefixTwo31 (a : (L.hom m z).X q) (b : (L.hom d m).X j)
    (v : Walk L y d) (u : Walk L x t) (c : (L.hom t y).X l)
    (h : (cons a (.cons b v)).deg+(l-1+u.deg)+(1+1)=n) :
    Slot (nativeStructure31 L) (.cons a (.cons b v)) u h c = 0 := by
  cases v with
  | nil => exact nativeStructure31_higher a b c u (by simp only [deg_cons,deg_nil] at h ⊢;omega)
  | cons e v => exact nativeStructure31_higher a b e (v.append (.cons c u)) (by
      simp only [deg_append,deg_cons,deg_nil] at h ⊢
      omega)

theorem nativeMuSlot_oneBoth31 (a : (L.hom y z).X q) (c : (L.hom t y).X l)
    (b : (L.hom d t).X j) (u : Walk L x d)
    (h : (cons a (.nil y)).deg+(l-1+(cons b u).deg)+(1+1)=n) :
    Slot (nativeStructure31 L) (.cons a (.nil y)) (.cons b u) h c = 0 :=
  nativeStructure31_higher a c b u (by simp only [deg_cons,deg_nil] at h ⊢;omega)

theorem nativeMuSlot_suffixTwo31 (a : (L.hom y z).X q) (b : (L.hom d y).X j)
    (c : (L.hom t d).X l) (u : Walk L x t)
    (h : 0+(q-1+(cons b (.cons c u)).deg)+(1+1)=n) :
    Slot (nativeStructure31 L) (.nil z) (.cons b (.cons c u)) h a = 0 :=
  nativeStructure31_higher a b c u (by simp only [deg_cons,deg_nil] at h ⊢;omega)

theorem nativeMuSlot_unary31 (a : (L.hom x y).X q) (h : 0+(q-1+0)+(1+1)=n) (e : q+1=n) :
    Slot (nativeStructure31 L) (.nil y) (.nil x) h a =
      rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d q a) :=
  nativeStructure31_one a (by simp only [deg_cons,deg_nil];omega) e

theorem nativeMuSlot_binaryLeft31 (a : (L.hom y z).X q) (b : (L.hom x y).X j)
    (h : (cons a (.nil y)).deg+(j-1+0)+(1+1)=n) (e : q+j=n) :
    Slot (nativeStructure31 L) (.cons a (.nil y)) (.nil x) h b =
      rawDiffTransportLM31 (L.hom x z) e (twist (q-1) (L.m rfl a b)) :=
  nativeStructure31_two a b (by simp only [deg_cons,deg_nil];omega) e

theorem nativeMuSlot_binaryRight31 (a : (L.hom y z).X q) (b : (L.hom x y).X j)
    (h : 0+(q-1+(cons b (.nil x)).deg)+(1+1)=n) (e : q+j=n) :
    Slot (nativeStructure31 L) (.nil z) (.cons b (.nil x)) h a =
      rawDiffTransportLM31 (L.hom x z) e (twist (q-1) (L.m rfl a b)) :=
  nativeStructure31_two a b (by simp only [deg_cons,deg_nil];omega) e

#print axioms nativeMuSlot_prefixTwo31
#print axioms nativeMuSlot_oneBoth31
#print axioms nativeMuSlot_suffixTwo31
#print axioms nativeMuSlot_unary31
#print axioms nativeMuSlot_binaryLeft31
#print axioms nativeMuSlot_binaryRight31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
