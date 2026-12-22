import HigherReconstruction.HRMarkedGeneralCupTraceValues

/-!
# Prepending a fixed original walk to every listed cut
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300

def AuditLiteralCut.withFixedPrefix (C : AuditLiteralCut L x y) (v : Walk L y z) :
    AuditLiteralCut L x z := ⟨C.middle,v.append C.pre,C.tail⟩

theorem audit_literal_cut_trace_fixed_prefix (v : Walk L y z) (u : Walk L d y) (w : Walk L x d) :
    audit_literal_cut_trace (v.append u) w =
      (audit_literal_cut_trace u w).map (fun C => C.withFixedPrefix v) := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    let U := Walk.cons (y:=i) (z:=j) a (.nil i)
    let C : AuditLiteralCut L x z := ⟨j,v.append u,.cons a w⟩
    change C :: audit_literal_cut_trace ((v.append u).append U) w =
      C :: ((audit_literal_cut_trace (u.append U) w).map (fun C' => C'.withFixedPrefix v))
    rw [audit_cup_slot_append_assoc v u U,ih (u.append U)]

#print axioms audit_literal_cut_trace_fixed_prefix
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
