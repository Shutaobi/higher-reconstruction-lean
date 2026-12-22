import HigherReconstruction.HRMarkedOriginalGraphFold
import HigherReconstruction.HRMarkedGeneralCupScanPrefix
import HigherReconstruction.DiagonalWalkCoeffs

/-!
# A word starting on the left is pure left or has a folded zero

For the actual triangular graph, the only way out of a left object
toward the right involves a forbidden zero hom component. The strict
fold retains that exact zero slot through all subsequent arrows.
The classifier stores either the entire pure-left original word or
an actual zero slot in the folded word. A true multilinear cochain
vanishes on the latter, even after any fixed prefix.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

inductive AuditWalkSuppliedZero (L : Table.{u,v,w} k S) (x : S) :
    ∀ {y : S}, Walk L x y → Prop
  | first {y z : S} {p : ℤ} (w : Walk L x y) :
      AuditWalkSuppliedZero L x (.cons (0 : (L.hom y z).X p) w)
  | later {y z : S} {p : ℤ} (a : (L.hom y z).X p) (w : Walk L x y)
      (h : AuditWalkSuppliedZero L x w) :
      AuditWalkSuppliedZero L x (.cons a w)

theorem audit_supplied_zero_word_prefix (f : TermsAt L r) (hf : Multilinear f)
    (w : Walk L x y) (H : AuditWalkSuppliedZero L x w) (v : Walk L y z)
    (h : (v.append w).deg+r=n) : f (v.append w) h=0 := by
  induction H with
  | @first i j p u =>
    have h₀ : v.deg+(p-1+u.deg)+r=n := by rw [deg_append,deg_cons] at h; exact h
    obtain ⟨E,he⟩ := hf (p:=p) v u h₀
    exact (he 0).trans (map_zero _)
  | @later i j p a u hh ih =>
    let U := Walk.cons (y:=i) (z:=j) a (.nil i)
    let V := v.append U
    have e : V.append u = v.append (.cons a u) := audit_cup_slot_append_assoc v U u
    have h₁ : (V.append u).deg+r=n := (congrArg (fun u₀ : Walk L x z => u₀.deg+r) e).trans h
    exact (term_congr f e.symm).trans (ih V h₁)

theorem audit_supplied_zero_word (f : TermsAt L r) (hf : Multilinear f)
    (w : Walk L x y) (H : AuditWalkSuppliedZero L x w) (h : w.deg+r=n) : f w h=0 :=
  audit_supplied_zero_word_prefix f hf w H (.nil y) h

#print axioms audit_supplied_zero_word_prefix
#print axioms audit_supplied_zero_word
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

inductive AuditOriginalGraphLeftView (F : L.Embedding M) (a : S) :
    ∀ {b : S ⊕ T}, Walk (glue F) (.inl a) b → Type (max u v (max w s))
  | pure {b : S} (w : Walk L a b) :
      AuditOriginalGraphLeftView F a (w.map (left F))
  | forbidden {b : S ⊕ T} {w : Walk (glue F) (.inl a) b}
      (h : AuditWalkSuppliedZero M (F.obj a) (auditGraphFoldWalk F w)) :
      AuditOriginalGraphLeftView F a w

def auditOriginalGraphLeftView {a : S} {b : S ⊕ T} (w : Walk (glue F) (.inl a) b) :
    AuditOriginalGraphLeftView F a w := by
  induction w with
  | nil => exact .pure (.nil a)
  | @cons i j p z w ih =>
    cases ih with
    | pure v =>
      cases j with
      | inl t => exact .pure (.cons (L:=L) z v)
      | inr t =>
        apply AuditOriginalGraphLeftView.forbidden
        change AuditWalkSuppliedZero M (F.obj a)
          (.cons (0 : (M.hom _ t).X p) (auditGraphFoldWalk F (v.map (left F))))
        exact .first _
    | forbidden H =>
      exact .forbidden (.later (auditGraphFoldHom F i j p z) (auditGraphFoldWalk F w) H)

#print axioms auditOriginalGraphLeftView
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
