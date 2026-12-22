import HigherReconstruction.HRMarkedRelativeWalkFaces

/-! Pushing the four actual signed faces along the literal embedding.
The two exterior faces use the embedding's strict multiplication;
the interior faces stay the exact source differential and product. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d e : S} {p q r n : ℤ}

def auditAlongPushTerms31 (f : TermsAt L r) : AuditAlongTerms F r :=
  fun {x y n} w h => F.push x y n (f w h)

theorem audit_along_front_push31 (f : TermsAt L r) (u : Walk L x y) (h : u.deg+r+1=n) :
    auditAlongFront F (auditAlongPushTerms31 F f) u h = F.push x y n (front f u h) := by
  cases u with
  | nil => exact (map_zero _).symm
  | @cons y z p a u =>
    have hn : p+(u.deg+r)=n := by rw [deg_cons] at h; omega
    change twist (r*(p-1)) (M.m hn (F.push y z p a) (F.push x y (u.deg+r) (f u rfl))) =
      F.push x z n (twist (r*(p-1)) (L.m hn a (f u rfl)))
    rw [twist_map]
    exact congrArg (twist (r*(p-1))) (F.arrow.mul hn a (f u rfl)).symm

theorem audit_along_inside_push31 (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    auditAlongInside F (auditAlongPushTerms31 F f) v a u h =
      F.push x z n (inside f v a u h) := by
  unfold auditAlongInside inside auditAlongSlot Slot auditAlongPushTerms31
  rw [map_neg,twist_map]

theorem audit_along_collapse_push31 (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom e d).X q) (u : Walk L x e) (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    auditAlongCollapse F (auditAlongPushTerms31 F f) v a b u h =
      F.push x z n (collapse f v a b u h) := by
  unfold auditAlongCollapse collapse auditAlongSlot Slot auditAlongPushTerms31
  rw [twist_map]

theorem audit_along_final_push31 (f : TermsAt L r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    auditAlongFinal F (auditAlongPushTerms31 F f) v a h =
      F.push x z n (finalFace f v a h) := by
  have hn : (v.deg+r)+p=n := by omega
  change -twist (v.deg+r) (M.m hn (F.push y z (v.deg+r) (f v rfl)) (F.push x y p a)) =
    F.push x z n (-twist (v.deg+r) (L.m hn (f v rfl) a))
  rw [map_neg,twist_map]
  exact congrArg (fun z : (M.hom (F.obj x) (F.obj z)).X n => -twist (v.deg+r) z)
    (F.arrow.mul hn (f v rfl) a).symm

theorem audit_along_following_push31 (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    auditAlongFollowing F (auditAlongPushTerms31 F f) v a u h =
      F.push x z n (following f v a u h) := by
  cases u with
  | nil => exact audit_along_final_push31 F f v a h
  | cons b u => exact audit_along_collapse_push31 F f v a b u h

#print axioms audit_along_front_push31
#print axioms audit_along_inside_push31
#print axioms audit_along_collapse_push31
#print axioms audit_along_final_push31
#print axioms audit_along_following_push31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
