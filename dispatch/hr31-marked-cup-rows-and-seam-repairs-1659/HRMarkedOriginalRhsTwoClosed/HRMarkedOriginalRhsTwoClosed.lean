import HigherReconstruction.DiagonalWalkDegree

/-!
# The original signed closed two-arrow differential

For two actual closed homogeneous arrows, the only nonzero input
faces of the actual rhs are the front action, the one adjacent
merge, and the final action. The inside faces vanish by the
existing literal multilinearity at each actual slot.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p q r n : ℤ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

theorem audit_inside_at_closed_letter (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r+1=n) (ha : (L.hom d y).d p a=0) :
    inside f v a u h=0 := by
  have e : v.deg+((p+1)-1+u.deg)+r=n := by omega
  obtain ⟨E,read⟩ := hf (p:=p+1) v u e
  change -twist (v.deg+r) (Slot f v u e ((L.hom d y).d p a)) = 0
  rw [ha,read,map_zero,DiagonalEnriched.twist_zero,neg_zero]

theorem audit_original_rhs_two_closed_letters (f : TermsAt L r) (hf : Multilinear f)
    (a : (L.hom d z).X p) (b : (L.hom x d).X q)
    (ha : (L.hom d z).d p a=0) (hb : (L.hom x d).d q b=0)
    (h : (p-1+(q-1+0))+r+1=n) :
    rhs f (.cons a (.cons b (.nil x))) (n:=n) h =
      front f (.cons a (.cons b (.nil x))) (n:=n) h +
        (collapse f (.nil z) a b (.nil x) (n:=n) (by simp only [deg_nil]; omega) +
          finalFace f (.cons a (.nil d)) b (n:=n) (by rw [deg_cons,deg_nil]; omega)) := by
  have first : (Walk.nil (L:=L) z).deg+(p-1+(q-1+0))+r+1=n := by rw [deg_nil,zero_add,h]
  have last : (Walk.cons a (.nil d)).deg+(q-1+0)+r+1=n := by rw [deg_cons,deg_nil]; omega
  change front f (.cons a (.cons b (.nil x))) (n:=n) h +
      (inside f (.nil z) a (.cons b (.nil x)) first +
        collapse f (.nil z) a b (.nil x) first +
        (inside f (.cons a (.nil d)) b (.nil x) last + finalFace f (.cons a (.nil d)) b last+0)) =
    front f (.cons a (.cons b (.nil x))) (n:=n) h +
      (collapse f (.nil z) a b (.nil x) first+finalFace f (.cons a (.nil d)) b last)
  rw [audit_inside_at_closed_letter f hf (.nil z) a (.cons b (.nil x)) first ha,
    audit_inside_at_closed_letter f hf (.cons a (.nil d)) b (.nil x) last hb,add_zero,zero_add,zero_add]

#print axioms audit_inside_at_closed_letter
#print axioms audit_original_rhs_two_closed_letters
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
