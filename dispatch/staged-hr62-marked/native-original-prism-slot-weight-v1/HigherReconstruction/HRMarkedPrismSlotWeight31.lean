import HigherReconstruction.HRMarkedGeneralLiteralSlotTrace

/-! Every slot in the literal trace has the weight of its original
whole word, including the prefix already moved to the left. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S}

theorem audit_prism_literal_slot_path31 (v : Walk L y z) (w : Walk L x y)
    (C : AuditLiteralSlot L x z) (hC : C ∈ audit_literal_slot_trace v w) :
    C.pre.append (.cons C.arrow C.tail) = v.append w := by
  induction w with
  | nil =>
    change C ∈ ([] : List (AuditLiteralSlot L x z)) at hC
    cases hC
  | @cons i j p a w ih =>
    let U := Walk.cons (y:=i) (z:=j) a (Walk.nil (L:=L) i)
    let V := v.append U
    change C ∈ (⟨i,j,p,v,a,w⟩ : AuditLiteralSlot L x z) ::
      audit_literal_slot_trace V w at hC
    rcases List.mem_cons.mp hC with hC | hC
    · subst C
      rfl
    · exact (ih V hC).trans (audit_cup_slot_append_assoc v U w)

theorem audit_prism_literal_slot_weight31 (v : Walk L y z) (w : Walk L x y)
    (C : AuditLiteralSlot L x z) (hC : C ∈ audit_literal_slot_trace v w) :
    C.pre.deg+(C.gr-1+C.tail.deg)=v.deg+w.deg := by
  rw [← deg_cons C.arrow C.tail, ← deg_append,
    audit_prism_literal_slot_path31 v w C hC, deg_append]

#print axioms audit_prism_literal_slot_path31
#print axioms audit_prism_literal_slot_weight31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
