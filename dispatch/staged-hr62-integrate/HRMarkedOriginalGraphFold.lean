import HigherReconstruction.DiagonalWalk
import HigherReconstruction.DiagonalGraphTable

/-!
# The strict fold of the original triangular graph into its right table

The actual graph maps left objects by F and preserves right objects.
The mixed hom complex is already the right hom complex. The forbidden
direction maps by zero. In particular each original seam reads as the
actual target identity. This is not claimed to be a quasi-equivalence.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800

def auditGraphFoldObj : S ⊕ T → T
  | .inl a => F.obj a
  | .inr b => b

def auditGraphFoldHom (a b : S ⊕ T) (p : ℤ) :
    ((glue F).hom a b).X p →ₗ[k] (M.hom (auditGraphFoldObj F a) (auditGraphFoldObj F b)).X p :=
  match a,b with
  | .inl x,.inl y => F.push x y p
  | .inl _,.inr _ => 0
  | .inr _,.inl _ => LinearMap.id
  | .inr _,.inr _ => LinearMap.id

theorem audit_original_graph_fold_preserves_id (a : S ⊕ T) :
    auditGraphFoldHom F a a 0 ((glue F).id a) = M.id (auditGraphFoldObj F a) := by
  cases a with
  | inl x => exact F.arrow.one x
  | inr y => rfl

theorem audit_original_graph_fold_preserves_d (a b : S ⊕ T) (p : ℤ)
    (z : ((glue F).hom a b).X p) :
    auditGraphFoldHom F a b (p+1) (((glue F).hom a b).d p z) =
      (M.hom (auditGraphFoldObj F a) (auditGraphFoldObj F b)).d p (auditGraphFoldHom F a b p z) := by
  cases a <;> cases b
  · exact Graph.map_d F z
  · change (0 : (M.hom _ _).X (p+1)) = (M.hom _ _).d p 0
    rw [map_zero]
  · rfl
  · rfl

theorem audit_original_graph_fold_preserves_mul {a b c : S ⊕ T} {p q n : ℤ}
    (e : p+q=n) (x : ((glue F).hom b c).X p) (y : ((glue F).hom a b).X q) :
    auditGraphFoldHom F a c n ((glue F).m e x y) =
      M.m e (auditGraphFoldHom F b c p x) (auditGraphFoldHom F a b q y) := by
  cases a <;> cases b <;> cases c
  all_goals first
    | exact Graph.map_mul F e x y
    | rfl
    | simp [auditGraphFoldHom,auditGraphFoldObj,glue,times,edge,LinearMap.comp_apply]

def auditGraphFoldWalk {a b : S ⊕ T} (w : Walk (glue F) a b) :
    Walk M (auditGraphFoldObj F a) (auditGraphFoldObj F b) :=
  Walk.rec (motive:=fun b _ => Walk M (auditGraphFoldObj F a) (auditGraphFoldObj F b))
    (.nil (auditGraphFoldObj F a)) (fun x _ ih => .cons (auditGraphFoldHom F _ _ _ x) ih) w

theorem audit_original_graph_fold_walk_degree {a b : S ⊕ T} (w : Walk (glue F) a b) :
    (auditGraphFoldWalk F w).deg=w.deg := by
  induction w with
  | nil => rfl
  | @cons i j p x w ih =>
    change p-1+(auditGraphFoldWalk F w).deg=p-1+w.deg
    rw [ih]

theorem audit_original_graph_fold_left_word {a b : S} (w : Walk L a b) :
    auditGraphFoldWalk F (w.map (left F))=w.map F := by
  induction w with
  | nil => rfl
  | @cons i j p x w ih =>
    change Walk.cons (L:=M) (F.push i j p x) (auditGraphFoldWalk F (w.map (left F))) =
      Walk.cons (L:=M) (F.push i j p x) (w.map F)
    rw [ih]

theorem audit_original_graph_fold_right_word {a b : T} (w : Walk M a b) :
    auditGraphFoldWalk F (w.map (right F))=w := by
  induction w with
  | nil => rfl
  | @cons i j p x w ih =>
    change Walk.cons (L:=M) x (auditGraphFoldWalk F (w.map (right F))) = Walk.cons (L:=M) x w
    rw [ih]

theorem audit_original_graph_fold_seam (x : S) :
    auditGraphFoldHom F (.inr (F.obj x)) (.inl x) 0 (seam F x).val=M.id (F.obj x) := rfl

#print axioms audit_original_graph_fold_preserves_id
#print axioms audit_original_graph_fold_preserves_d
#print axioms audit_original_graph_fold_preserves_mul
#print axioms audit_original_graph_fold_walk_degree
#print axioms audit_original_graph_fold_left_word
#print axioms audit_original_graph_fold_right_word
#print axioms audit_original_graph_fold_seam
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
