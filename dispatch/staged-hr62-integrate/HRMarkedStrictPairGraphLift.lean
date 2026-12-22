import HigherReconstruction.HRMarkedGraphLeftView
import HigherReconstruction.HRMarkedGraphFoldChainRead
import HigherReconstruction.DiagonalWalkTransfer

/-!
# A strictly matching pair of genuine cochains lifts to the actual graph

A pure-left word uses its literal left cochain. A word starting on
the right reads the literal folded word in the right cochain. A
word crossing the forbidden direction has an actual zero slot and
is assigned zero on the left. Exact strict compatibility of the
pair makes these values agree with the same folded right reading.
Closure and multilinearity are reflected through this actual fold.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open PointRecovery.Morita.Hoch
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {r : ℤ}
set_option maxHeartbeats 3800000
set_option maxRecDepth 7700

def auditStrictPairGraphTerms (fa : TermsAt L r) (fb : TermsAt M r) :
    TermsAt (glue F) r :=
  fun {a b n} =>
    match a,b return ∀ w : Walk (glue F) a b, w.deg+r=n → ((glue F).hom a b).X n with
    | .inr a,.inl b => fun w h => fb (auditGraphFoldWalk F w) (n:=n)
        (by rw [audit_original_graph_fold_walk_degree,h])
    | .inr a,.inr b => fun w h => fb (auditGraphFoldWalk F w) (n:=n)
        (by rw [audit_original_graph_fold_walk_degree,h])
    | .inl a,.inr b => fun _ _ => 0
    | .inl a,.inl b => fun w h =>
        if H : ∃ u : Walk L a b, u.map (left F)=w then
          fa (Classical.choose H) (n:=n) (by
            rw [← deg_map (left F) (Classical.choose H),Classical.choose_spec H,h])
        else 0

theorem audit_strict_pair_graph_terms_fold
    (fa : TermsAt L r) (fb : TermsAt M r) (H : Fits F fa fb) (hb : Multilinear fb) :
    AuditGraphFoldFits F (auditStrictPairGraphTerms F fa fb) fb := by
  intro a b n w hw
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      by_cases h : ∃ u : Walk L x y, u.map (left F)=w
      · let u := Classical.choose h
        have E : u.map (left F)=w := Classical.choose_spec h
        have hu : u.deg+r=n := by rw [← deg_map (left F) u,E,hw]
        have V : auditGraphFoldWalk F w=u.map F :=
          (congrArg (auditGraphFoldWalk F) E.symm).trans (audit_original_graph_fold_left_word F u)
        have A : auditStrictPairGraphTerms F fa fb w (n:=n) hw=fa u hu := by
          unfold auditStrictPairGraphTerms
          rw [dif_pos h]
        rw [A]
        exact (H u hu).trans (term_congr fb V.symm)
      · have Q : AuditWalkSuppliedZero M (F.obj x) (auditGraphFoldWalk F w) := by
          cases auditOriginalGraphLeftView F w with
          | pure u => exact False.elim (h ⟨u,rfl⟩)
          | forbidden q => exact q
        have A : auditStrictPairGraphTerms F fa fb w (n:=n) hw=0 := by
          unfold auditStrictPairGraphTerms
          rw [dif_neg h]
        rw [A,map_zero]
        exact (audit_supplied_zero_word fb hb (auditGraphFoldWalk F w) Q
          (by rw [audit_original_graph_fold_walk_degree,hw])).symm
    | inr y =>
      have Q : AuditWalkSuppliedZero M (F.obj x) (auditGraphFoldWalk F w) := by
        cases auditOriginalGraphLeftView F w with
        | forbidden q => exact q
      change 0=fb (auditGraphFoldWalk F w) (n:=n) _
      exact (audit_supplied_zero_word fb hb (auditGraphFoldWalk F w) Q
        (by rw [audit_original_graph_fold_walk_degree,hw])).symm
  | inr x => cases b <;> rfl

def auditStrictPairGraphCycle (hF : ∀ a b p, Function.Injective (F.push a b p))
    (ca : Walk.Cycle L r) (cb : Walk.Cycle M r) (H : Fits F ca.terms cb.terms) :
    Walk.Cycle (glue F) r :=
  let hf := audit_strict_pair_graph_terms_fold F ca.terms cb.terms H cb.linear
  ⟨auditStrictPairGraphTerms F ca.terms cb.terms,
    audit_original_graph_fold_linear_reflect F hF hf cb.linear,
    audit_original_graph_fold_closed_reflect F hf hF cb.cycle⟩

private theorem strictPairGraphCycleEq {U : Table.{u,v,w} k S} {a b : Walk.Cycle U r}
    (h : @a.terms = @b.terms) : a=b := by
  cases a
  cases b
  congr

theorem audit_strict_pair_graph_lift_left
    (hF : ∀ a b p, Function.Injective (F.push a b p))
    (ca : Walk.Cycle L r) (cb : Walk.Cycle M r) (H : Fits F ca.terms cb.terms) :
    Cycle.restrict (left_total F) (auditStrictPairGraphCycle F hF ca cb H)=ca := by
  let c := auditStrictPairGraphCycle F hF ca cb H
  apply strictPairGraphCycleEq
  funext x y n w h
  have h' : (w.map (left F)).deg+r=n := by rw [deg_map,h]
  have E : (Cycle.restrict (left_total F) c).terms w h=c.terms (w.map (left F)) h' :=
    (Cycle.restrict_eq (left_total F) c) w h
  apply hF x y n
  change F.push x y n ((Cycle.restrict (left_total F) c).terms w h) = _
  rw [E]
  have J := (audit_strict_pair_graph_terms_fold F ca.terms cb.terms H cb.linear)
    (w.map (left F)) h'
  exact J.trans ((term_congr cb.terms (audit_original_graph_fold_left_word F w)).trans (H w h).symm)

theorem audit_strict_pair_graph_lift_right
    (hF : ∀ a b p, Function.Injective (F.push a b p))
    (ca : Walk.Cycle L r) (cb : Walk.Cycle M r) (H : Fits F ca.terms cb.terms) :
    Cycle.restrict (right_total F) (auditStrictPairGraphCycle F hF ca cb H)=cb := by
  let c := auditStrictPairGraphCycle F hF ca cb H
  have extCycles : ∀ {u v : Walk.Cycle M r}, (@u.terms=@v.terms) → u=v := by
    intro u v E
    cases u
    cases v
    congr
  apply extCycles
  funext x y n w h
  have h' : (w.map (right F)).deg+r=n := by rw [deg_map,h]
  have E : (Cycle.restrict (right_total F) c).terms w h=c.terms (w.map (right F)) h' :=
    (Cycle.restrict_eq (right_total F) c) w h
  rw [E]
  have J := (audit_strict_pair_graph_terms_fold F ca.terms cb.terms H cb.linear)
    (w.map (right F)) h'
  exact J.trans (term_congr cb.terms (audit_original_graph_fold_right_word F w))

#print axioms audit_strict_pair_graph_terms_fold
#print axioms auditStrictPairGraphCycle
#print axioms audit_strict_pair_graph_lift_left
#print axioms audit_strict_pair_graph_lift_right
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
