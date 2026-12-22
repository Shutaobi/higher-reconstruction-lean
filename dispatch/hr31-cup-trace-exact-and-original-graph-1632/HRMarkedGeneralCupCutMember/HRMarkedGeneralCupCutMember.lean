import HigherReconstruction.HRMarkedGeneralCupTraceValues

/-!
# Every listed cup cut rejoins the literal original word
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

theorem audit_literal_cut_trace_path (v : Walk L y z) (w : Walk L x y)
    (C : AuditLiteralCut L x z) (hC : C ∈ audit_literal_cut_trace v w) :
    C.pre.append C.tail = v.append w := by
  induction w with
  | nil =>
    have h' : C ∈ [⟨x,v,.nil x⟩] := hC
    have eq : C = (⟨x,v,.nil x⟩ : AuditLiteralCut L x z) := List.mem_singleton.mp h'
    subst C
    rfl
  | @cons i j p a w ih =>
    let U : Walk L i j := .cons a (.nil i)
    let V := v.append U
    let B : AuditLiteralCut L x z := ⟨j,v,.cons a w⟩
    have h' : C ∈ B :: audit_literal_cut_trace V w := hC
    rcases List.mem_cons.mp h' with eq | ht
    · subst C
      rfl
    · exact (ih V ht).trans (audit_cup_slot_append_assoc v U w)

theorem audit_literal_cut_trace_weight (v : Walk L y z) (w : Walk L x y)
    (C : AuditLiteralCut L x z) (hC : C ∈ audit_literal_cut_trace v w) :
    C.pre.deg+C.tail.deg=v.deg+w.deg := by
  calc
    C.pre.deg+C.tail.deg = (C.pre.append C.tail).deg := (deg_append C.pre C.tail).symm
    _ = (v.append w).deg := congrArg (fun w : Walk L x z => w.deg) (audit_literal_cut_trace_path v w C hC)
    _ = v.deg+w.deg := deg_append v w

#print axioms audit_literal_cut_trace_path
#print axioms audit_literal_cut_trace_weight
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
