import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.HRMarkedGeneralLiteralSlotTrace

/-!
# Full original slot trace on a seamed graph word

After mapping the actual original prefix by left and tail by
F then right, the slot list is exactly left slots, the unique seam
slot, and right slots in order. The two inherited slot lists retain
their precise prefixes and suffixes, so this records the actual
signed-face inputs, not just counts.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}
  {x y z d : S}
set_option maxHeartbeats 3800000
set_option maxRecDepth 7900

def AuditLiteralSlot.mapLeg (A : AuditLiteralSlot L x z) (F : L.Embedding M) :
    AuditLiteralSlot M (F.obj x) (F.obj z) :=
  ⟨F.obj A.src,F.obj A.dst,A.gr,A.pre.map F,F.push A.src A.dst A.gr A.arrow,A.tail.map F⟩

theorem audit_literal_slot_trace_map_leg (F : L.Embedding M) (v : Walk L y z) (w : Walk L x y) :
    audit_literal_slot_trace (v.map F) (w.map F) =
      (audit_literal_slot_trace v w).map (fun A => A.mapLeg F) := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    let U := Walk.cons (y:=i) (z:=j) a (.nil i)
    let W := Walk.cons (y:=F.obj i) (z:=F.obj j) (F.push i j p a) (.nil (F.obj i))
    have H : (v.append U).map F=(v.map F).append W := by rw [map_append]; rfl
    rw [map_cons]
    change (⟨F.obj i,F.obj j,p,v.map F,F.push i j p a,w.map F⟩ : AuditLiteralSlot M (F.obj x) (F.obj z)) ::
        audit_literal_slot_trace ((v.map F).append W) (w.map F) =
      (⟨F.obj i,F.obj j,p,v.map F,F.push i j p a,w.map F⟩ : AuditLiteralSlot M (F.obj x) (F.obj z)) ::
        ((audit_literal_slot_trace (v.append U) w).map (fun A => A.mapLeg F))
    rw [← H,ih (v.append U)]

def AuditLiteralSlot.withLiteralPrefix (A : AuditLiteralSlot L x y) (v : Walk L y z) :
    AuditLiteralSlot L x z :=
  ⟨A.src,A.dst,A.gr,v.append A.pre,A.arrow,A.tail⟩

theorem audit_literal_slot_trace_fixed_prefix (v : Walk L y z) (u : Walk L d y) (w : Walk L x d) :
    audit_literal_slot_trace (v.append u) w =
      (audit_literal_slot_trace u w).map (fun A => A.withLiteralPrefix v) := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    let U := Walk.cons (y:=i) (z:=j) a (.nil i)
    change (⟨i,j,p,v.append u,a,w⟩ : AuditLiteralSlot L x z) ::
        audit_literal_slot_trace ((v.append u).append U) w =
      (⟨i,j,p,v.append u,a,w⟩ : AuditLiteralSlot L x z) ::
        ((audit_literal_slot_trace (u.append U) w).map (fun A => A.withLiteralPrefix v))
    rw [audit_cup_slot_append_assoc v u U,ih (u.append U)]

private theorem auditPrismSlotRightNil (w : Walk L y z) : w.append (.nil y)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [append_cons,ih]

#print axioms audit_literal_slot_trace_map_leg
#print axioms audit_literal_slot_trace_fixed_prefix
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z : S}
set_option maxHeartbeats 3800000
set_option maxRecDepth 7900

def auditPrismSeamTail (C : AuditLiteralCut L x z) : Walk (glue F) (.inr (F.obj x)) (.inl C.middle) :=
  .cons (seam F C.middle).val ((C.tail.map F).map (right F))

def auditPrismSeamPrefix (C : AuditLiteralCut L x z) : Walk (glue F) (.inr (F.obj C.middle)) (.inl z) :=
  (C.pre.map (left F)).append (Walk.cons (L:=glue F) (y:=.inr (F.obj C.middle)) (z:=.inl C.middle)
    (seam F C.middle).val (Walk.nil (L:=glue F) (.inr (F.obj C.middle))))

def auditPrismLeftGraphSlot (C : AuditLiteralCut L x z) (A : AuditLiteralSlot L C.middle z) :
    AuditLiteralSlot (glue F) (.inr (F.obj x)) (.inl z) :=
  (A.mapLeg (left F)).after (auditPrismSeamTail F C)

def auditPrismSeamGraphSlot (C : AuditLiteralCut L x z) :
    AuditLiteralSlot (glue F) (.inr (F.obj x)) (.inl z) :=
  ⟨.inr (F.obj C.middle),.inl C.middle,0,C.pre.map (left F),(seam F C.middle).val,
    (C.tail.map F).map (right F)⟩

def auditPrismRightGraphSlot (C : AuditLiteralCut L x z) (A : AuditLiteralSlot L x C.middle) :
    AuditLiteralSlot (glue F) (.inr (F.obj x)) (.inl z) :=
  ((A.mapLeg F).mapLeg (right F)).withLiteralPrefix (auditPrismSeamPrefix F C)

theorem audit_prism_original_slot_trace (C : AuditLiteralCut L x z) :
    audit_literal_slot_trace (Walk.nil (L:=glue F) (.inl z)) (auditSeamAtCut F C) =
      ((audit_literal_slot_trace (.nil z) C.pre).map (auditPrismLeftGraphSlot F C)) ++
        auditPrismSeamGraphSlot F C ::
          ((audit_literal_slot_trace (.nil C.middle) C.tail).map (auditPrismRightGraphSlot F C)) := by
  change audit_literal_slot_trace (Walk.nil (L:=glue F) (.inl z))
      ((C.pre.map (left F)).append (auditPrismSeamTail F C)) = _
  rw [audit_literal_slot_trace_append]
  have EL := audit_literal_slot_trace_map_leg (left F) (Walk.nil (L:=L) z) C.pre
  change audit_literal_slot_trace (Walk.nil (L:=glue F) (.inl z)) (C.pre.map (left F)) = _ at EL
  rw [EL,List.map_map]
  change ((audit_literal_slot_trace (.nil z) C.pre).map (auditPrismLeftGraphSlot F C)) ++
     (auditPrismSeamGraphSlot F C ::
       audit_literal_slot_trace (auditPrismSeamPrefix F C) ((C.tail.map F).map (right F))) = _
  have ER := audit_literal_slot_trace_fixed_prefix (auditPrismSeamPrefix F C)
    (Walk.nil (L:=glue F) (.inr (F.obj C.middle))) ((C.tail.map F).map (right F))
  rw [auditPrismSlotRightNil] at ER
  rw [ER]
  have ERa := audit_literal_slot_trace_map_leg (right F)
    (Walk.nil (L:=M) (F.obj C.middle)) (C.tail.map F)
  have ERb := audit_literal_slot_trace_map_leg F (Walk.nil (L:=L) C.middle) C.tail
  change audit_literal_slot_trace (Walk.nil (L:=glue F) (.inr (F.obj C.middle)))
      ((C.tail.map F).map (right F)) = _ at ERa
  change audit_literal_slot_trace (Walk.nil (L:=M) (F.obj C.middle)) (C.tail.map F) = _ at ERb
  rw [ERa,ERb,List.map_map,List.map_map]
  all_goals rfl

#print axioms audit_prism_original_slot_trace
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
