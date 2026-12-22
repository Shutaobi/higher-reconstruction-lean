import HigherReconstruction.HRMarkedGeneralCupTraceValues

/-!
# Appending the same terminal arrow to the original cut trace

All the old cuts extend their literal right suffix by that arrow.
Exactly one new cut appears: the complete prefix with empty right
suffix. This is the cut counterpart to the exact marked-slot
append trace.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p : ℤ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

def AuditLiteralCut.after (C : AuditLiteralCut L d z) (w : Walk L x d) :
    AuditLiteralCut L x z :=
  ⟨C.middle,C.pre,C.tail.append w⟩

theorem audit_literal_cut_trace_append_one (v : Walk L y z) (u : Walk L d y)
    (a : (L.hom x d).X p) :
    audit_literal_cut_trace v (u.append (.cons a (.nil x))) =
      (audit_literal_cut_trace v u).map (fun C => C.after (.cons a (.nil x))) ++
        [⟨x,v.append (u.append (.cons a (.nil x))),.nil x⟩] := by
  induction u with
  | nil => rfl
  | @cons i j p₀ b u ih =>
    let W := Walk.cons a (.nil x)
    let U := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append U
    have eqV : V.append (u.append W) = v.append (.cons b (u.append W)) :=
      audit_cup_slot_append_assoc v U (u.append W)
    change (⟨j,v,.cons b (u.append W)⟩ : AuditLiteralCut L x z) ::
        audit_literal_cut_trace V (u.append W) =
      ((⟨j,v,.cons b (u.append W)⟩ : AuditLiteralCut L x z) ::
        (audit_literal_cut_trace V u).map (fun C => C.after W)) ++
          [⟨x,v.append (.cons b (u.append W)),.nil x⟩]
    rw [ih V,eqV]
    rfl

#print axioms audit_literal_cut_trace_append_one
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
