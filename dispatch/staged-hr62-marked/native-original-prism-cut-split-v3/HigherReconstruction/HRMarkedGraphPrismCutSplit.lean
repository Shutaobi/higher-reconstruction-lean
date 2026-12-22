import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.HRMarkedGeneralCupCutTraceAppendOne
import HigherReconstruction.HRMarkedGeneralCupCutTraceFixedPrefix

/-!
# Ordered cut partition at one changed literal slot

For an arbitrary replaced letter and full surrounding words, the
cuts of the exact new word come from the earlier prefix (including
the cut just before the letter) and the later suffix (starting just
after it). There is no duplicate central cut. The reused cut/slot
interchange can therefore evaluate unary and merge rows without
changing the chosen original representative.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d e : S} {p : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

private theorem auditPrismCutRightNil (v : Walk L y z) : v.append (.nil y)=v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,ih]

theorem audit_literal_cut_trace_split_at_slot (v : Walk L y z) (u : Walk L d y)
    (a : (L.hom e d).X p) (w : Walk L x e) :
    audit_literal_cut_trace v (u.append (.cons a w)) =
      ((audit_literal_cut_trace v u).map (fun C => C.after (.cons a w))) ++
        audit_literal_cut_trace ((v.append u).append (.cons a (.nil e))) w := by
  induction u with
  | nil =>
    rw [append_nil,auditPrismCutRightNil]
    rfl
  | @cons i j q b u ih =>
    let U := Walk.cons (y:=i) (z:=j) b (.nil i)
    let V := v.append U
    have A : V.append u=v.append (.cons b u) := audit_cup_slot_append_assoc v U u
    change (⟨j,v,.cons b (u.append (.cons a w))⟩ : AuditLiteralCut L x z) ::
        audit_literal_cut_trace V (u.append (.cons a w)) =
      (⟨j,v,.cons b (u.append (.cons a w))⟩ : AuditLiteralCut L x z) ::
        (((audit_literal_cut_trace V u).map (fun C => C.after (.cons a w))) ++
          audit_literal_cut_trace ((v.append (.cons b u)).append (.cons a (.nil e))) w)
    rw [ih V,A]

theorem audit_literal_cut_trace_between_slot_sides (v : Walk L d z)
    (a : (L.hom e d).X p) (w : Walk L x e) :
    audit_literal_cut_trace (.nil z) (v.append (.cons a w)) =
      ((audit_literal_cut_trace (.nil z) v).map (fun C => C.after (.cons a w))) ++
        ((audit_literal_cut_trace (.nil e) w).map
          (fun C => C.withFixedPrefix (v.append (.cons a (.nil e))))) := by
  rw [audit_literal_cut_trace_split_at_slot]
  change _ ++ audit_literal_cut_trace (v.append (.cons a (.nil e))) w = _
  have H := audit_literal_cut_trace_fixed_prefix (v.append (.cons a (.nil e))) (Walk.nil (L:=L) e) w
  rw [auditPrismCutRightNil] at H
  rw [H]

#print axioms audit_literal_cut_trace_split_at_slot
#print axioms audit_literal_cut_trace_between_slot_sides
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
