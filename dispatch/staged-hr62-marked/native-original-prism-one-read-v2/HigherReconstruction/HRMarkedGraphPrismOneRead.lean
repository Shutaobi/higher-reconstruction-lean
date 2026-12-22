import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.HRMarkedGraphSeamTwoWordBoundary

/-!
# Exact one-letter read of the original all-cut seam prism

There are exactly two actual cuts of the original one-letter walk.
The negative initial term reads the seam before the pushed arrow;
the other term is the signed literal left arrow followed by its
seam. An arbitrary homogeneous cochain can be read this way.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {p r n : ℤ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800

theorem audit_seam_prism_one_letter_read (f : TermsAt (glue F) r)
    (a : (L.hom x y).X p) (h : (p-1)+(r-1)=n) :
    auditSeamPrism F f (.cons a (.nil x)) n =
      -f (auditSeamWordRight F a) (n:=n) (by change 0-1+(p-1+0)+r=n; omega) +
      -twist (p-1) (f (auditSeamWordLeft F a) (n:=n) (by change p-1+(0-1+0)+r=n; omega)) := by
  let w : Walk L x y := .cons a (.nil x)
  let A : AuditLiteralCut L x y := ⟨y,.nil y,w⟩
  let B : AuditLiteralCut L x y := ⟨x,w,.nil x⟩
  have HVec : audit_literal_cut_trace (.nil y) w=[A,B] := rfl
  have ha : A∈audit_literal_cut_trace (.nil y) w := by rw [HVec]; exact List.mem_cons.mpr (Or.inl rfl)
  have hb : B∈audit_literal_cut_trace (.nil y) w := by
    rw [HVec]
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have e : w.deg+(r-1)=n := by change (p-1+0)+(r-1)=n; omega
  have HA := audit_seam_prism_accepts_each_actual_cut F f w e A ha
  have HB := audit_seam_prism_accepts_each_actual_cut F f w e B hb
  have fA : auditSeamAtCut F A=auditSeamWordRight F a := rfl
  have fB : auditSeamAtCut F B=auditSeamWordLeft F a := rfl
  unfold auditSeamPrism
  change ((audit_literal_cut_trace (.nil y) w).map (auditSeamPrismPiece F f n)).sum = _
  rw [HVec]
  change auditSeamPrismPiece F f n A + (auditSeamPrismPiece F f n B+0) = _
  rw [add_zero,HA,HB]
  change -twist 0 (f (auditSeamAtCut F A) (n:=n) _) +
      -twist (p-1+0) (f (auditSeamAtCut F B) (n:=n) _) = _
  have E : twist (0:ℤ) (f (auditSeamAtCut F A) (n:=n)
      (by rw [audit_seam_at_cut_weight]; change 0+(p-1+0)-1+r=n; omega)) =
      f (auditSeamAtCut F A) (n:=n)
        (by rw [audit_seam_at_cut_weight]; change 0+(p-1+0)-1+r=n; omega) := by simp [twist]
  rw [E]
  have hB : (auditSeamAtCut F B).deg+r=n := by
    rw [audit_seam_at_cut_weight]
    change (p-1+0)+0-1+r=n
    omega
  have E' : twist (p-1+0) (f (auditSeamAtCut F B) hB) =
      twist (p-1) (f (auditSeamAtCut F B) hB) :=
    congrArg (fun q : ℤ => twist q (f (auditSeamAtCut F B) hB)) (add_zero (p-1))
  exact congrArg₂ (·+·)
    (congrArg Neg.neg (term_congr f fA))
    ((congrArg Neg.neg E').trans
      (congrArg (fun t => -twist (p-1) t) (term_congr f fB)))

#print axioms audit_seam_prism_one_letter_read
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
