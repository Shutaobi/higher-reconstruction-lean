import HigherReconstruction.HRMarkedGraphFullPrismPushFaces31

/-! Sum the pushed literal faces on the entire original word scan. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d : S} {p r n : ℤ}

theorem audit_along_scan_push31 (f : TermsAt L r) (v : Walk L y z) (u : Walk L x y)
    (h : v.deg+u.deg+r+1=n) :
    auditAlongScan F (auditAlongPushTerms31 F f) v u h = F.push x z n (scan f v u h) := by
  induction u with
  | nil => exact (map_zero _).symm
  | @cons i j p a u ih =>
    let V := v.append (.cons a (.nil i))
    have hV : V.deg+u.deg+r+1=n := by
      dsimp only [V]
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    change auditAlongInside F (auditAlongPushTerms31 F f) v a u h +
      auditAlongFollowing F (auditAlongPushTerms31 F f) v a u h +
      auditAlongScan F (auditAlongPushTerms31 F f) V u hV =
        F.push x z n (inside f v a u h + following f v a u h + scan f V u hV)
    rw [map_add,map_add,audit_along_inside_push31,audit_along_following_push31,ih]

theorem audit_along_rhs_push31 (f : TermsAt L r) (u : Walk L x y) (h : u.deg+r+1=n) :
    auditAlongRhs F (auditAlongPushTerms31 F f) u h = F.push x y n (rhs f u h) := by
  rw [auditAlongRhs,rhs,map_add,audit_along_front_push31,audit_along_scan_push31]

#print axioms audit_along_scan_push31
#print axioms audit_along_rhs_push31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
