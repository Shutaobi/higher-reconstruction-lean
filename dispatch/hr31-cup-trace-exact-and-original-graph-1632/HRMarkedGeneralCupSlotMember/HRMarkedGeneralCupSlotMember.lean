import HigherReconstruction.HRMarkedGeneralLiteralSlotTrace

/-!
# Every marked event is the literal original word

A slot record from the trace is not merely a degree match: its
same prefix, homogeneous arrow and suffix concatenate to the exact
original Walk. The corresponding equality of weights follows.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

theorem audit_literal_slot_trace_path (v : Walk L y z) (w : Walk L x y)
    (A : AuditLiteralSlot L x z) (hA : A ∈ audit_literal_slot_trace v w) :
    A.pre.append (.cons A.arrow A.tail) = v.append w := by
  induction w with
  | nil =>
    change A ∈ ([] : List (AuditLiteralSlot L x z)) at hA
    exact (List.not_mem_nil hA).elim
  | @cons i j p a w ih =>
    let U : Walk L i j := .cons a (.nil i)
    let V := v.append U
    let B : AuditLiteralSlot L x z := ⟨i,j,p,v,a,w⟩
    have h : A ∈ B :: audit_literal_slot_trace V w := hA
    rcases List.mem_cons.mp h with eq | h'
    · subst A
      rfl
    · exact (ih V h').trans (audit_cup_slot_append_assoc v U w)

theorem audit_literal_slot_trace_weight (v : Walk L y z) (w : Walk L x y)
    (A : AuditLiteralSlot L x z) (hA : A ∈ audit_literal_slot_trace v w) :
    A.pre.deg+(A.gr-1+A.tail.deg)=v.deg+w.deg := by
  calc
    A.pre.deg+(A.gr-1+A.tail.deg) = (A.pre.append (.cons A.arrow A.tail)).deg := by
      rw [deg_append,deg_cons]
    _ = (v.append w).deg := congrArg (fun w : Walk L x z => w.deg)
      (audit_literal_slot_trace_path v w A hA)
    _ = v.deg+w.deg := deg_append v w

#print axioms audit_literal_slot_trace_path
#print axioms audit_literal_slot_trace_weight
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
