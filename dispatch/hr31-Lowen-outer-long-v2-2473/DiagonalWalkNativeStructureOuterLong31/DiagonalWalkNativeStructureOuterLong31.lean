import HigherReconstruction.DiagonalWalkNativeStructureOuterSupport31
import HigherReconstruction.DiagonalSignedInsert

/-! The outer native structure cochain has no term after crossing
two letters, since the inserted block always contributes one slot. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t m : S} {p q j n : ℤ}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

theorem endingsNativeOuterLong31 (f : TermsAt L (p+1))
    (a : (L.hom m z).X q) (b : (L.hom d m).X j) (v : Walk L y d) (w : Walk L x t) :
    ∀ (u : Walk L t y) (h : (cons a (.cons b v)).deg+u.deg+w.deg+(1+p+1)=n),
      endings (n:=n) (nativeStructure31 L) f (.cons a (.cons b v)) u w h=0 := by
  induction w with
  | nil =>
      intro u h
      rw [endings_nil,nativeMuSlot_prefixTwo31]
  | cons c w ih =>
      intro u h
      rw [endings_cons,nativeMuSlot_prefixTwo31,zero_add]
      exact ih _ _

theorem beginningsNativeOuterLong31 (f : TermsAt L (p+1))
    (a : (L.hom m z).X q) (b : (L.hom d m).X j) (w : Walk L x y) :
    ∀ (v : Walk L y d) (h : (cons a (.cons b v)).deg+w.deg+(1+p+1)=n),
      beginnings (n:=n) (nativeStructure31 L) f (.cons a (.cons b v)) w h=0 := by
  induction w with
  | nil =>
      intro v h
      rw [beginnings_nil,endingsNativeOuterLong31]
  | cons c w ih =>
      intro v h
      rw [beginnings_cons,endingsNativeOuterLong31,zero_add]
      let v' := v.append (.cons c (.nil _))
      have h' : (cons a (.cons b v')).deg+w.deg+(1+p+1)=n := by
        change q-1+(j-1+(v.append (.cons c (.nil _))).deg)+w.deg+(1+p+1)=n
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons,deg_cons,deg_cons] at h
        omega
      change twist _ (beginnings (nativeStructure31 L) f (.cons a (.cons b v')) w h')=0
      rw [ih v' h']
      simp [twist]

#print axioms endingsNativeOuterLong31
#print axioms beginningsNativeOuterLong31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
