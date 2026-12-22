import HigherReconstruction.DiagonalWalk

/-!
# Literal last-arrow decomposition of the original Walk

No walk is replaced by an isomorphic word. The empty case is the
original nil; otherwise the same input is its actual prefix
followed by one homogeneous arrow.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w}

/-- The rightmost arrow of the same word, including its actual object
and degree. The snoc expression occurs in the indexed type. -/
inductive AuditLastShape (L : Table.{u,v,w} k S) (x : S) :
    {z : S} → Walk L x z → Type (max v w)
  | nil : AuditLastShape L x (.nil x)
  | snoc {y z : S} {p : ℤ} (u : Walk L y z) (a : (L.hom x y).X p) :
      AuditLastShape L x (u.append (.cons a (.nil x)))

variable {L : Table.{u,v,w} k S} {x z : S}

def auditLastShape (w : Walk L x z) : AuditLastShape L x w := by
  induction w with
  | nil => exact .nil
  | cons b w ih =>
    cases ih with
    | nil => exact .snoc (.nil _) b
    | snoc u a => exact .snoc (.cons b u) a

#print axioms auditLastShape
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
