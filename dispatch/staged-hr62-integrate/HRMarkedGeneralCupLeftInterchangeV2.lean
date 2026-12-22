import HigherReconstruction.HRMarkedGeneralCupTraceValues

/-!
# Finite-sum interchange for actual marks in the first cup factor

Each value is evaluated on the exact original triple of preceding
word, marked homogeneous arrow, remainder of the left factor, and
right factor. First summing cuts and then marks equals summing marks
and then their later cuts. The proof is a cut/slot rearrangement,
independent of any choice of the evaluation of that same event.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800

structure AuditLeftCupEvent (L : Table.{u,v,w} k S) (x z : S) where
  beforeObj : S
  afterObj : S
  cutObj : S
  gr : ℤ
  before : Walk L afterObj z
  marked : (L.hom beforeObj afterObj).X gr
  leftTail : Walk L cutObj beforeObj
  right : Walk L x cutObj

def AuditLiteralSlot.withRight (A : AuditLiteralSlot L y z) (w : Walk L x y) :
    AuditLeftCupEvent L x z :=
  ⟨A.src,A.dst,y,A.gr,A.pre,A.arrow,A.tail,w⟩

def AuditLiteralSlot.withLaterCut (A : AuditLiteralSlot L y z)
    (C : AuditLiteralCut L x A.src) : AuditLeftCupEvent L x z :=
  ⟨A.src,A.dst,C.middle,A.gr,A.pre,A.arrow,C.pre,C.tail⟩

variable {M : Type*} [AddCommMonoid M]

def auditLeftByCut (K : AuditLeftCupEvent L x z → M) (C : AuditLiteralCut L x z) : M :=
  ((audit_literal_slot_trace (.nil z) C.pre).map (fun A => K (A.withRight C.tail))).sum

def auditLeftByExistingSlot (K : AuditLeftCupEvent L x z → M)
    (w : Walk L x y) (A : AuditLiteralSlot L y z) : M :=
  ((audit_literal_cut_trace A.tail w).map (fun C => K (A.withLaterCut C))).sum

def auditLeftByNewSlot (K : AuditLeftCupEvent L x z → M) (A : AuditLiteralSlot L x z) : M :=
  ((audit_literal_cut_trace (.nil A.src) A.tail).map (fun C => K (A.withLaterCut C))).sum

private theorem leftCupSumPointAdd {T : Type*} (xs : List T) (F G : T → M) :
    (xs.map (fun x => F x+G x)).sum = (xs.map F).sum+(xs.map G).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add_add_add_comm (F a) (G a) (List.map F xs).sum (List.map G xs).sum

private theorem leftExistingEmpty (K : AuditLeftCupEvent L x z → M)
    (A : AuditLiteralSlot L x z) :
    auditLeftByExistingSlot K (.nil x) A = K (A.withRight (.nil x)) :=
  add_zero _

private theorem leftExistingFirst {m : S} {p : ℤ} (K : AuditLeftCupEvent L x z → M)
    (a : (L.hom m y).X p) (w : Walk L x m) (A : AuditLiteralSlot L y z) :
    auditLeftByExistingSlot K (.cons a w) A =
      K (A.withRight (.cons a w)) +
        auditLeftByExistingSlot K w (A.after (.cons a (.nil m))) := rfl

theorem audit_left_cup_sum_interchange (K : AuditLeftCupEvent L x z → M)
    (v : Walk L y z) (w : Walk L x y) :
    ((audit_literal_cut_trace v w).map (auditLeftByCut K)).sum =
      ((audit_literal_slot_trace (.nil z) v).map (auditLeftByExistingSlot K w)).sum +
        ((audit_literal_slot_trace v w).map (auditLeftByNewSlot K)).sum := by
  induction w with
  | nil =>
    have he : auditLeftByExistingSlot K (.nil x) = fun A => K (A.withRight (.nil x)) :=
      funext (leftExistingEmpty K)
    change auditLeftByCut K ⟨x,v,.nil x⟩ + 0 =
      ((audit_literal_slot_trace (.nil z) v).map (auditLeftByExistingSlot K (.nil x))).sum + 0
    rw [he]
    rfl
  | @cons i j p a w ih =>
    let U : Walk L i j := .cons a (.nil i)
    let V := v.append U
    let old := audit_literal_slot_trace (.nil z) v
    let cut : AuditLiteralCut L x z := ⟨j,v,.cons a w⟩
    let early : AuditLiteralSlot L i z := ⟨i,j,p,v,a,.nil i⟩
    let newMark : AuditLiteralSlot L x z := ⟨i,j,p,v,a,w⟩
    let F : AuditLiteralSlot L j z → M := fun A => K (A.withRight (.cons a w))
    let G : AuditLiteralSlot L j z → M := fun A => auditLeftByExistingSlot K w (A.after U)
    let next := ((audit_literal_slot_trace V w).map (auditLeftByNewSlot K)).sum
    have hs : audit_literal_slot_trace (.nil z) V =
        old.map (fun A => A.after U) ++ [early] :=
      audit_literal_slot_trace_append (.nil z) v U
    have Hfun : auditLeftByExistingSlot K (.cons a w) = fun A => F A+G A :=
      funext (leftExistingFirst K a w)
    have Hsum : (old.map (auditLeftByExistingSlot K (.cons a w))).sum =
        (old.map F).sum+(old.map G).sum := by
      rw [Hfun,leftCupSumPointAdd]
    change auditLeftByCut K cut + ((audit_literal_cut_trace V w).map (auditLeftByCut K)).sum =
        (old.map (auditLeftByExistingSlot K (.cons a w))).sum+(auditLeftByNewSlot K newMark+next)
    rw [ih V,hs,List.map_append,List.sum_append,List.map_map,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Hsum]
    change (old.map F).sum+(((old.map G).sum+auditLeftByNewSlot K newMark)+next) =
      ((old.map F).sum+(old.map G).sum)+(auditLeftByNewSlot K newMark+next)
    ac_rfl

#print axioms audit_left_cup_sum_interchange
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
