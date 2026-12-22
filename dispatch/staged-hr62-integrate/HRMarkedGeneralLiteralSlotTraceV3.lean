import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Enumerating the actual marked slots of the original Walk

Each event retains the actual homogeneous arrow, its original
ordered prefix and suffix, and both object endpoints. Appending two
walks partitions this single enumeration: prefix marks keep the
whole suffix appended, and suffix marks see the whole prefix. This
is a combinatorial rearrangement of original paths, not an
assumption of a canonical Hochschild model.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

structure AuditLiteralSlot (L : Table.{u,v,w} k S) (x z : S) where
  src : S
  dst : S
  gr : ℤ
  pre : Walk L dst z
  arrow : (L.hom src dst).X gr
  tail : Walk L x src

def AuditLiteralSlot.after (a : AuditLiteralSlot L d z) (w : Walk L x d) :
    AuditLiteralSlot L x z :=
  ⟨a.src,a.dst,a.gr,a.pre,a.arrow,a.tail.append w⟩

def audit_literal_slot_trace (v : Walk L y z) (w : Walk L x y) : List (AuditLiteralSlot L x z) :=
  Walk.rec (motive:=fun y _ => Walk L y z → List (AuditLiteralSlot L x z))
    (fun _ => [])
    (fun {i j p} a w ih v =>
      (⟨i,j,p,v,a,w⟩ : AuditLiteralSlot L x z) :: ih (v.append (.cons a (.nil i)))) w v

private theorem slotTraceRightNil (v : Walk L y z) : v.append (.nil y) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,ih]

theorem audit_literal_slot_trace_append (v : Walk L y z) (u : Walk L d y) (w : Walk L x d) :
    audit_literal_slot_trace v (u.append w) =
      (audit_literal_slot_trace v u).map (fun t => t.after w) ++
        audit_literal_slot_trace (v.append u) w := by
  induction u with
  | nil =>
    rw [slotTraceRightNil]
    rfl
  | @cons i j p a u ih =>
    let cut := Walk.cons (y:=i) (z:=j) a (.nil i)
    let V := v.append cut
    have eqV : V.append u = v.append (.cons a u) := audit_cup_slot_append_assoc v cut u
    change (⟨i,j,p,v,a,u.append w⟩ : AuditLiteralSlot L x z) ::
        audit_literal_slot_trace V (u.append w) =
      ((⟨i,j,p,v,a,u.append w⟩ : AuditLiteralSlot L x z) ::
        (audit_literal_slot_trace V u).map (fun t => t.after w)) ++
          audit_literal_slot_trace (v.append (.cons a u)) w
    rw [ih V,eqV]
    rfl

#print axioms audit_literal_slot_trace_append
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
