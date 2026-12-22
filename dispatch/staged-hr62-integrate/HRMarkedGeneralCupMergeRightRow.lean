import HigherReconstruction.HRMarkedGeneralCupSignedEventValues

/-!
# The exact earlier-cut row of one original adjacent-merge event

All cuts of the literal prefix before the marked arrow are accounted
for. The last such cut is immediately before that very arrow; the
remaining earlier cuts are the already proved right adjacent-merge scan.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m o : S} {p q r s n : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700

private theorem mergeRightRowRightNil (v : Walk L y z) : v.append (.nil y) = v := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [append_cons,ih]

private theorem mergeRightRowLastCongr (f : TermsAt L r) (g : TermsAt L s)
    (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o) {u v : Walk L y z}
    {hu : u.deg+(0+(p-1+(q-1+w.deg)))+(r+s)+1=n}
    {hv : v.deg+(0+(p-1+(q-1+w.deg)))+(r+s)+1=n}
    (e : u=v) :
    auditMergeRightCupPiece (k:=k) (L:=L) f g u (.nil y) a b₀ w hu =
      auditMergeRightCupPiece (k:=k) (L:=L) f g v (.nil y) a b₀ w hv := by
  subst v
  rfl

theorem audit_merge_right_scan_eq_event_row (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o)
    (h : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n) :
    auditMergeRightCupScanTo (k:=k) (L:=L) f g v u a b₀ w h +
      auditMergeRightCupPiece (k:=k) (L:=L) f g (v.append u) (.nil y) a b₀ w
        (by rw [deg_append,deg_nil]; omega) =
      ((audit_literal_cut_trace v u).map (fun C =>
        auditRightMergeEventValue (k:=k) (L:=L) f g n
          ⟨C.middle,d,y,p,C.pre,C.tail,a,.cons b₀ w⟩)).sum := by
  induction u with
  | nil =>
    have hn : v.deg+(0+(p-1+(q-1+w.deg)))+(r+s)+1=n := h
    have ht : (v.append (.nil y)).deg+(0+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      rw [mergeRightRowRightNil]
      exact hn
    change 0 + auditMergeRightCupPiece (k:=k) (L:=L) f g (v.append (.nil y)) (.nil y) a b₀ w ht =
      auditRightMergeEventValue (k:=k) (L:=L) f g n ⟨y,d,y,p,v,.nil y,a,.cons b₀ w⟩+0
    rw [zero_add,add_zero,audit_right_merge_event_value (k:=k) (L:=L) f g v (.nil y) a b₀ w hn]
    exact mergeRightRowLastCongr (k:=k) (L:=L) f g a b₀ w (mergeRightRowRightNil v)
  | @cons i j p₀ b u ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append cut
    have ht : V.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      change (v.append (.cons b (.nil i))).deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have e : V.append u=v.append (.cons b u) := audit_cup_slot_append_assoc v cut u
    have h₁ : (v.append (.cons b u)).deg+(0+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      rw [deg_append]
      omega
    have h₂ : (V.append u).deg+(0+(p-1+(q-1+w.deg)))+(r+s)+1=n := by rw [e]; exact h₁
    change (auditMergeRightCupPiece (k:=k) (L:=L) f g v (.cons b u) a b₀ w h +
        auditMergeRightCupScanTo (k:=k) (L:=L) f g V u a b₀ w ht) +
      auditMergeRightCupPiece (k:=k) (L:=L) f g (v.append (.cons b u)) (.nil y) a b₀ w h₁ =
      auditRightMergeEventValue (k:=k) (L:=L) f g n ⟨j,d,y,p,v,.cons b u,a,.cons b₀ w⟩ +
        ((audit_literal_cut_trace V u).map (fun C =>
          auditRightMergeEventValue (k:=k) (L:=L) f g n
            ⟨C.middle,d,y,p,C.pre,C.tail,a,.cons b₀ w⟩)).sum
    rw [audit_right_merge_event_value (k:=k) (L:=L) f g v (.cons b u) a b₀ w h,add_assoc,← ih V ht]
    exact congrArg (fun Y => auditMergeRightCupPiece (k:=k) (L:=L) f g v (.cons b u) a b₀ w h +
        (auditMergeRightCupScanTo (k:=k) (L:=L) f g V u a b₀ w ht+Y))
      (mergeRightRowLastCongr (k:=k) (L:=L) f g a b₀ w (hu:=h₁) (hv:=h₂) e.symm)

theorem audit_merge_right_row_empty_tail (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom x y).X p) :
    ((audit_literal_cut_trace v u).map (fun C =>
      auditRightMergeEventValue (k:=k) (L:=L) f g n
        ⟨C.middle,x,y,p,C.pre,C.tail,a,.nil x⟩)).sum = 0 := by
  induction u with
  | nil =>
    change auditRightMergeEventValue (k:=k) (L:=L) f g n
      ⟨y,x,y,p,v,.nil y,a,.nil x⟩+0=0
    rw [audit_right_merge_event_empty (k:=k) (L:=L) f g v (.nil y) a,add_zero]
  | @cons i j p₀ b u ih =>
    let V := v.append (.cons b (.nil i))
    change auditRightMergeEventValue (k:=k) (L:=L) f g n
      ⟨j,x,y,p,v,.cons b u,a,.nil x⟩ +
        ((audit_literal_cut_trace V u).map (fun C =>
          auditRightMergeEventValue (k:=k) (L:=L) f g n
            ⟨C.middle,x,y,p,C.pre,C.tail,a,.nil x⟩)).sum=0
    rw [audit_right_merge_event_empty (k:=k) (L:=L) f g v (.cons b u) a,ih V,add_zero]

#print axioms audit_merge_right_row_empty_tail
#print axioms audit_merge_right_scan_eq_event_row
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
