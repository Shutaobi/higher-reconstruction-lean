import HigherReconstruction.HRMarkedGeneralCupSignedEventValues

/-!
# The exact earlier-cut row of one original unary event

All cuts of the literal prefix before the marked arrow are accounted
for. The last such cut is immediately before that very arrow; the
remaining earlier cuts are the already proved right unary scan.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {p r s n : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700

private theorem unaryRightRowRightNil (v : Walk L y z) : v.append (.nil y) = v := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [append_cons,ih]

private theorem unaryRightRowLastCongr (f : TermsAt L r) (g : TermsAt L s)
    (a : (L.hom d y).X p) (w : Walk L x d) {u v : Walk L y z}
    {hu : u.deg+(0+(p-1+w.deg))+(r+s)+1=n}
    {hv : v.deg+(0+(p-1+w.deg))+(r+s)+1=n}
    (e : u=v) :
    auditUnaryRightCupPiece (k:=k) (L:=L) f g u (.nil y) a w hu =
      auditUnaryRightCupPiece (k:=k) (L:=L) f g v (.nil y) a w hv := by
  subst v
  rfl

theorem audit_unary_right_scan_eq_event_row (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(u.deg+(p-1+w.deg))+(r+s)+1=n) :
    auditUnaryRightCupScanTo (k:=k) (L:=L) f g v u a w h +
      auditUnaryRightCupPiece (k:=k) (L:=L) f g (v.append u) (.nil y) a w
        (by rw [deg_append,deg_nil]; omega) =
      ((audit_literal_cut_trace v u).map (fun C =>
        auditRightUnaryEventValue (k:=k) (L:=L) f g n
          ⟨C.middle,d,y,p,C.pre,C.tail,a,w⟩)).sum := by
  induction u with
  | nil =>
    have hn : v.deg+(0+(p-1+w.deg))+(r+s)+1=n := h
    have ht : (v.append (.nil y)).deg+(0+(p-1+w.deg))+(r+s)+1=n := by
      rw [unaryRightRowRightNil]
      exact hn
    change 0 + auditUnaryRightCupPiece (k:=k) (L:=L) f g (v.append (.nil y)) (.nil y) a w ht =
      auditRightUnaryEventValue (k:=k) (L:=L) f g n ⟨y,d,y,p,v,.nil y,a,w⟩+0
    rw [zero_add,add_zero,audit_right_unary_event_value (k:=k) (L:=L) f g v (.nil y) a w hn]
    exact unaryRightRowLastCongr (k:=k) (L:=L) f g a w (unaryRightRowRightNil v)
  | @cons i j p₀ b u ih =>
    let cut := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append cut
    have ht : V.deg+(u.deg+(p-1+w.deg))+(r+s)+1=n := by
      change (v.append (.cons b (.nil i))).deg+(u.deg+(p-1+w.deg))+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have e : V.append u=v.append (.cons b u) := audit_cup_slot_append_assoc v cut u
    have h₁ : (v.append (.cons b u)).deg+(0+(p-1+w.deg))+(r+s)+1=n := by
      rw [deg_append]
      omega
    have h₂ : (V.append u).deg+(0+(p-1+w.deg))+(r+s)+1=n := by rw [e]; exact h₁
    change (auditUnaryRightCupPiece (k:=k) (L:=L) f g v (.cons b u) a w h +
        auditUnaryRightCupScanTo (k:=k) (L:=L) f g V u a w ht) +
      auditUnaryRightCupPiece (k:=k) (L:=L) f g (v.append (.cons b u)) (.nil y) a w h₁ =
      auditRightUnaryEventValue (k:=k) (L:=L) f g n ⟨j,d,y,p,v,.cons b u,a,w⟩ +
        ((audit_literal_cut_trace V u).map (fun C =>
          auditRightUnaryEventValue (k:=k) (L:=L) f g n
            ⟨C.middle,d,y,p,C.pre,C.tail,a,w⟩)).sum
    rw [audit_right_unary_event_value (k:=k) (L:=L) f g v (.cons b u) a w h,add_assoc,← ih V ht]
    exact congrArg (fun Y => auditUnaryRightCupPiece (k:=k) (L:=L) f g v (.cons b u) a w h +
        (auditUnaryRightCupScanTo (k:=k) (L:=L) f g V u a w ht+Y))
      (unaryRightRowLastCongr (k:=k) (L:=L) f g a w (hu:=h₁) (hv:=h₂) e.symm)

#print axioms audit_unary_right_scan_eq_event_row
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
