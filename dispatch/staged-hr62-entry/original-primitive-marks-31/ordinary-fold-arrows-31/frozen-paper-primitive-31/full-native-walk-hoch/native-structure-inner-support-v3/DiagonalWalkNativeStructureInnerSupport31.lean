import HigherReconstruction.DiagonalWalkNativeStructureCochain31
import HigherReconstruction.DiagonalWalkActualInsertionTerm31

/-! The literal signed brace into the uncurved structure has no
candidate after consuming three original letters. This separates the
unary/binary internal terms from spurious curvature and higher terms. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z a₀ d t m : S} {p q j l n : ℤ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

theorem slot_zero31 {f : TermsAt L p} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(q-1+u.deg)+p=n) :
    Slot f v u h (0 : (L.hom d y).X q) = 0 := by
  obtain ⟨F,hF⟩ := hf (p:=q) (n:=n) v u h
  exact (hF 0).trans (map_zero F)

theorem slot_neg31 {f : TermsAt L p} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(q-1+u.deg)+p=n) (a : (L.hom d y).X q) :
    Slot f v u h (-a) = -Slot f v u h a := by
  obtain ⟨F,hF⟩ := hf (p:=q) (n:=n) v u h
  rw [hF (-a),hF a,map_neg]

theorem slot_twist31 {f : TermsAt L p} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(q-1+u.deg)+p=n)
    (s : ℤ) (a : (L.hom d y).X q) :
    Slot f v u h (twist s a) = twist s (Slot f v u h a) := by
  obtain ⟨F,hF⟩ := hf (p:=q) (n:=n) v u h
  rw [hF (twist s a),hF a,twist_map]

theorem endings_nativeStructure31_higher {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L d z) (a : (L.hom t d).X q) (b : (L.hom m t).X j) (c : (L.hom a₀ m).X l)
    (w : Walk L x y) :
    ∀ (u : Walk L y a₀) (h : v.deg+(cons a (.cons b (.cons c u))).deg+w.deg+(p+1+1)=n),
      endings (n:=n) f (nativeStructure31 L) v (.cons a (.cons b (.cons c u))) w h = 0 := by
  induction w with
  | nil =>
      intro u h
      rw [endings_nil,nativeStructure31_higher,slot_zero31 hf]
  | @cons y t' r e w ih =>
      intro u h
      let u' := u.append (.cons e (.nil y))
      have he : v.deg+(cons a (.cons b (.cons c u'))).deg+w.deg+(p+1+1)=n := by
        change v.deg+(q-1+(j-1+(l-1+(u.append (.cons e (.nil y))).deg)))+w.deg+(p+1+1)=n
        rw [deg_append,deg_cons,deg_nil]
        simp only [deg_cons] at h
        omega
      rw [endings_cons,nativeStructure31_higher,slot_zero31 hf,zero_add]
      exact ih u' he

theorem endings_nativeStructure31_two {f : TermsAt L (p+1)} (hf : Multilinear f)
    (v : Walk L d z) (a : (L.hom t d).X q) (b : (L.hom y t).X j)
    (w : Walk L x y) (h : v.deg+(cons a (.cons b (.nil y))).deg+w.deg+(p+1+1)=n) :
    endings (n:=n) f (nativeStructure31 L) v (.cons a (.cons b (.nil y))) w h =
      insertionTerm31 f (nativeStructure31 L) v (.cons a (.cons b (.nil y))) w h := by
  cases w with
  | nil => rfl
  | @cons y t' r c w =>
      rw [endings_cons]
      have he : v.deg+(cons a (.cons b (.cons c (.nil y)))).deg+w.deg+(p+1+1)=n := by
        rw [deg_cons,deg_cons,deg_cons,deg_nil]
        rw [deg_cons,deg_cons,deg_nil,deg_cons] at h
        omega
      have h0 := endings_nativeStructure31_higher hf v a b c w (.nil y) he
      change insertionTerm31 f (nativeStructure31 L) v (.cons a (.cons b (.nil _))) (.cons c w) h +
        endings f (nativeStructure31 L) v (.cons a (.cons b (.cons c (.nil y)))) w he =
          insertionTerm31 f (nativeStructure31 L) v (.cons a (.cons b (.nil _))) (.cons c w) h
      rw [h0,add_zero]

#print axioms slot_zero31
#print axioms slot_neg31
#print axioms slot_twist31
#print axioms endings_nativeStructure31_higher
#print axioms endings_nativeStructure31_two
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
