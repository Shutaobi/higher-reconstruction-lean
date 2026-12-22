import HigherReconstruction.HRMarkedOriginalGraphFold
import HigherReconstruction.DiagonalWalkCoeffs

/-!
# Literal fold reads reflect multilinearity on the actual graph

The actual fold is componentwise injective when F is. A same-word
output equality to a right-table cochain then transfers the true
linear slot map back through the exact range of the fold. The
argument does not claim that the fold is full or a quasi-equivalence.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {a b c d : S ⊕ T} {p r n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

theorem audit_original_graph_fold_hom_injective
    (hF : ∀ x y p, Function.Injective (F.push x y p)) (a b : S ⊕ T) (p : ℤ) :
    Function.Injective (auditGraphFoldHom F a b p) := by
  cases a <;> cases b
  · exact hF _ _ _
  · intro x y _
    exact Subsingleton.elim x y
  · exact Function.injective_id
  · exact Function.injective_id

theorem audit_original_graph_fold_walk_append (v : Walk (glue F) b c) (w : Walk (glue F) a b) :
    auditGraphFoldWalk F (v.append w) = (auditGraphFoldWalk F v).append (auditGraphFoldWalk F w) := by
  induction v with
  | nil => rfl
  | @cons i j q z v ih =>
    change Walk.cons (L:=M) (auditGraphFoldHom F i j q z) (auditGraphFoldWalk F (v.append w)) =
      Walk.cons (L:=M) (auditGraphFoldHom F i j q z)
        ((auditGraphFoldWalk F v).append (auditGraphFoldWalk F w))
    rw [ih]

def AuditGraphFoldFits (f : TermsAt (glue F) r) (g : TermsAt M r) : Prop :=
  ∀ {a b : S ⊕ T} {n : ℤ} (w : Walk (glue F) a b) (h : w.deg+r=n),
    auditGraphFoldHom F a b n (f w h) =
      g (auditGraphFoldWalk F w) (n:=n) (by rw [audit_original_graph_fold_walk_degree,h])

theorem audit_original_graph_fold_slot {f : TermsAt (glue F) r} {g : TermsAt M r}
    (H : AuditGraphFoldFits F f g)
    (v : Walk (glue F) b c) (w : Walk (glue F) a d)
    (h : v.deg+(p-1+w.deg)+r=n) (x : ((glue F).hom d b).X p) :
    auditGraphFoldHom F a c n (Slot f v w h x) =
      Slot g (auditGraphFoldWalk F v) (auditGraphFoldWalk F w) (n:=n)
        (by rw [audit_original_graph_fold_walk_degree,audit_original_graph_fold_walk_degree,h])
        (auditGraphFoldHom F d b p x) := by
  unfold Slot
  have h₀ : (v.append (.cons x w)).deg+r=n := by rw [deg_append,deg_cons,h]
  refine (H (v.append (.cons x w)) h₀).trans (term_congr g ?_)
  rw [audit_original_graph_fold_walk_append]
  rfl

theorem audit_original_graph_fold_linear_reflect
    (hF : ∀ x y p, Function.Injective (F.push x y p))
    {f : TermsAt (glue F) r} {g : TermsAt M r}
    (H : AuditGraphFoldFits F f g) (hg : Multilinear g) : Multilinear f := by
  intro a b c d p n v w h
  have hf : (auditGraphFoldWalk F v).deg+(p-1+(auditGraphFoldWalk F w).deg)+r=n := by
    rw [audit_original_graph_fold_walk_degree,audit_original_graph_fold_walk_degree,h]
  obtain ⟨T,HT⟩ := hg (p:=p) (n:=n) (auditGraphFoldWalk F v) (auditGraphFoldWalk F w) hf
  let V := auditGraphFoldHom F a c n
  have hV : Function.Injective V := audit_original_graph_fold_hom_injective F hF a c n
  let G := T.comp (auditGraphFoldHom F d b p)
  have hG (z : ((glue F).hom d b).X p) : V (Slot f v w h z)=G z :=
    (audit_original_graph_fold_slot F H v w h z).trans (HT _)
  let GG : ((glue F).hom d b).X p →ₗ[k] LinearMap.range V :=
    G.codRestrict (LinearMap.range V) (fun z => ⟨Slot f v w h z,hG z⟩)
  let E := LinearEquiv.ofInjective V hV
  refine ⟨E.symm.toLinearMap.comp GG,?_⟩
  intro z
  apply hV
  change V (Slot f v w h z) = V (E.symm (GG z))
  exact (hG z).trans (congrArg Subtype.val (E.apply_symm_apply (GG z))).symm

#print axioms audit_original_graph_fold_hom_injective
#print axioms audit_original_graph_fold_slot
#print axioms audit_original_graph_fold_linear_reflect
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
