import HigherReconstruction.HRMarkedGeneralCupCutTraceAppendOne

/-!
# Finite-sum interchange for actual marks in the second cup factor

Append the same last arrow. Every old cut extends its right suffix;
each old marked event keeps its original left prefix and receives
that same extended suffix. The one new marked event pairs with
exactly the old cuts, while the new terminal cut has no right marks.
Thus the two orders sum the same typed original events.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S}
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

private theorem rightEventAppendRightNil (v : Walk L y z) : v.append (.nil y)=v := by
  induction v with
  | nil => rfl
  | cons a w ih => rw [append_cons,ih]

private theorem auditWalkSnocInduction (P : ∀ {a b : S}, Walk L a b → Prop)
    (base : ∀ a, P (.nil a))
    (step : ∀ {a b c : S} {p : ℤ} (u : Walk L b c) (x : (L.hom a b).X p),
      P u → P (u.append (.cons x (.nil a))))
    (w : Walk L x z) : P w := by
  have extend : ∀ {a b : S} (u : Walk L a b) {c : S} (v : Walk L b c),
      P v → P (v.append u) := by
    intro a b u
    induction u with
    | nil =>
      intro c v hv
      rw [rightEventAppendRightNil]
      exact hv
    | @cons i j p a u ih =>
      intro c v hv
      rw [← audit_cup_slot_append_assoc v (.cons a (.nil i)) u]
      exact ih (v.append (.cons a (.nil i))) (step v a hv)
  exact extend w (.nil z) (base z)

structure AuditRightCupEvent (L : Table.{u,v,w} k S) (x z : S) where
  cutObj : S
  beforeObj : S
  afterObj : S
  gr : ℤ
  left : Walk L cutObj z
  rightPrefix : Walk L afterObj cutObj
  marked : (L.hom beforeObj afterObj).X gr
  rightTail : Walk L x beforeObj

def AuditRightCupEvent.after (A : AuditRightCupEvent L d z) (w : Walk L x d) :
    AuditRightCupEvent L x z :=
  ⟨A.cutObj,A.beforeObj,A.afterObj,A.gr,A.left,A.rightPrefix,A.marked,A.rightTail.append w⟩

def AuditLiteralSlot.withLeft (A : AuditLiteralSlot L x y) (v : Walk L y z) :
    AuditRightCupEvent L x z :=
  ⟨y,A.src,A.dst,A.gr,v,A.pre,A.arrow,A.tail⟩

def AuditLiteralSlot.withEarlierCut (A : AuditLiteralSlot L x z)
    (C : AuditLiteralCut L A.dst z) : AuditRightCupEvent L x z :=
  ⟨C.middle,A.src,A.dst,A.gr,C.pre,C.tail,A.arrow,A.tail⟩

variable {M : Type*} [AddCommMonoid M]

def auditRightByCut (K : AuditRightCupEvent L x z → M) (C : AuditLiteralCut L x z) : M :=
  ((audit_literal_slot_trace (.nil C.middle) C.tail).map (fun A => K (A.withLeft C.pre))).sum

def auditRightBySlot (K : AuditRightCupEvent L x z → M) (A : AuditLiteralSlot L x z) : M :=
  ((audit_literal_cut_trace (.nil z) A.pre).map (fun C => K (A.withEarlierCut C))).sum

private theorem rightCupSumPointAdd {T : Type*} (xs : List T) (F G : T → M) :
    (xs.map (fun x => F x+G x)).sum = (xs.map F).sum+(xs.map G).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add_add_add_comm (F a) (G a) (List.map F xs).sum (List.map G xs).sum

private theorem rightByCutAppend {p : ℤ} (K : AuditRightCupEvent L x z → M)
    (a : (L.hom x d).X p) (C : AuditLiteralCut L d z) :
    auditRightByCut K (C.after (.cons a (.nil x))) =
      auditRightByCut (fun b => K (b.after (.cons a (.nil x)))) C +
        K ⟨C.middle,x,d,p,C.pre,C.tail,a,.nil x⟩ := by
  let w := Walk.cons a (.nil x)
  have hs : audit_literal_slot_trace (.nil C.middle) (C.tail.append w) =
      (audit_literal_slot_trace (.nil C.middle) C.tail).map (fun A => A.after w) ++
        [⟨x,d,p,C.tail,a,.nil x⟩] :=
    audit_literal_slot_trace_append (.nil C.middle) C.tail w
  change ((audit_literal_slot_trace (.nil C.middle) (C.tail.append w)).map
    (fun A => K (A.withLeft C.pre))).sum = _
  rw [hs,List.map_append,List.sum_append,List.map_map,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]

theorem audit_right_cup_sum_interchange (K : AuditRightCupEvent L x z → M) (w : Walk L x z) :
    ((audit_literal_cut_trace (.nil z) w).map (auditRightByCut K)).sum =
      ((audit_literal_slot_trace (.nil z) w).map (auditRightBySlot K)).sum := by
  let P : ∀ {a b : S}, Walk L a b → Prop := fun {a b} u =>
    ∀ K : AuditRightCupEvent L a b → M,
      ((audit_literal_cut_trace (.nil b) u).map (auditRightByCut K)).sum =
        ((audit_literal_slot_trace (.nil b) u).map (auditRightBySlot K)).sum
  suffices hP : P w from hP K
  apply auditWalkSnocInduction (k:=k) (L:=L) P _ _ w
  · intro a K
    change (0 : M)+0=0
    exact add_zero _
  · intro a b c p u t ih K
    let W := Walk.cons t (.nil a)
    let Ko : AuditRightCupEvent L b c → M := fun e => K (e.after W)
    let cuts := audit_literal_cut_trace (.nil c) u
    let slots := audit_literal_slot_trace (.nil c) u
    let terminal : AuditLiteralCut L a c := ⟨a,u.append W,.nil a⟩
    let newest : AuditLiteralSlot L a c := ⟨a,b,p,u,t,.nil a⟩
    have hc : audit_literal_cut_trace (.nil c) (u.append W) =
        cuts.map (fun C => C.after W) ++ [terminal] :=
      audit_literal_cut_trace_append_one (.nil c) u t
    have hs : audit_literal_slot_trace (.nil c) (u.append W) =
        slots.map (fun A => A.after W) ++ [newest] :=
      audit_literal_slot_trace_append (.nil c) u W
    have Hterm : auditRightByCut K terminal = 0 := rfl
    have Hfun : (fun C : AuditLiteralCut L b c => auditRightByCut K (C.after W)) =
        fun C => auditRightByCut Ko C+K ⟨C.middle,a,b,p,C.pre,C.tail,t,.nil a⟩ :=
      funext (rightByCutAppend K t)
    change ((audit_literal_cut_trace (.nil c) (u.append W)).map (auditRightByCut K)).sum =
      ((audit_literal_slot_trace (.nil c) (u.append W)).map (auditRightBySlot K)).sum
    rw [hc,hs,List.map_append,List.map_append,List.sum_append,List.sum_append,
      List.map_map,List.map_map,List.map_cons,List.map_cons,List.map_nil,List.map_nil,
      List.sum_cons,List.sum_cons,List.sum_nil,List.sum_nil,Hterm,add_zero,add_zero,add_zero]
    change (cuts.map (fun C => auditRightByCut K (C.after W))).sum =
      (slots.map (auditRightBySlot Ko)).sum+
        (cuts.map (fun C => K ⟨C.middle,a,b,p,C.pre,C.tail,t,.nil a⟩)).sum
    rw [Hfun,rightCupSumPointAdd]
    exact congrArg (· + (cuts.map (fun C => K ⟨C.middle,a,b,p,C.pre,C.tail,t,.nil a⟩)).sum) (ih Ko)

#print axioms audit_right_cup_sum_interchange
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
