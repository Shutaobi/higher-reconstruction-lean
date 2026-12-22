import HigherReconstruction.HRMarkedGraphFoldReflectLinear
import HigherReconstruction.DiagonalWalkClosed

/-!
# Same-word reading through the strict original graph fold is a chain map

Each actual differential face is mapped using the actual graph fold:
front/rear compositions, slot differential, and adjacent products.
A genuine graph cochain with this same-word read is closed if the
right cochain is closed, by injectivity on the actual hom component.
No quasi-equivalence of the fold is needed or asserted.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights DiagonalRight
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {a b c d e : S ⊕ T} {p q r n : ℤ}
  {f : TermsAt (glue F) r} {g : TermsAt M r}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7300

theorem audit_original_graph_fold_front (H : AuditGraphFoldFits F f g)
    (w : Walk (glue F) a b) (h : w.deg+r+1=n) :
    auditGraphFoldHom F a b n (front f w h) =
      front g (auditGraphFoldWalk F w) (n:=n) (by rw [audit_original_graph_fold_walk_degree,h]) := by
  cases w with
  | nil => rw [front_nil,map_zero]; rfl
  | @cons x y j t w =>
    change auditGraphFoldHom F a b n (front f (.cons t w) h) =
      front g (.cons (auditGraphFoldHom F x y j t) (auditGraphFoldWalk F w)) (n:=n) _
    rw [front_cons,front_cons,twist_map,audit_original_graph_fold_preserves_mul F,H w rfl]
    exact congrArg (twist _) (mright _ _ _)

theorem audit_original_graph_fold_inside (H : AuditGraphFoldFits F f g)
    (v : Walk (glue F) b c) (x : ((glue F).hom d b).X p) (w : Walk (glue F) a d)
    (h : v.deg+(p-1+w.deg)+r+1=n) :
    auditGraphFoldHom F a c n (inside f v x w h) =
      inside g (auditGraphFoldWalk F v) (auditGraphFoldHom F d b p x) (auditGraphFoldWalk F w)
        (n:=n) (by rw [audit_original_graph_fold_walk_degree,audit_original_graph_fold_walk_degree,h]) := by
  rw [inside,inside,map_neg,twist_map,audit_original_graph_fold_slot F H,
    audit_original_graph_fold_preserves_d F]
  exact congrArg Neg.neg (congrArg₂ twist (by rw [audit_original_graph_fold_walk_degree]) rfl)

theorem audit_original_graph_fold_collapse (H : AuditGraphFoldFits F f g)
    (v : Walk (glue F) b c) (x : ((glue F).hom d b).X p) (y : ((glue F).hom e d).X q)
    (w : Walk (glue F) a e) (h : v.deg+(p-1+(q-1+w.deg))+r+1=n) :
    auditGraphFoldHom F a c n (collapse f v x y w h) =
      collapse g (auditGraphFoldWalk F v) (auditGraphFoldHom F d b p x)
        (auditGraphFoldHom F e d q y) (auditGraphFoldWalk F w)
        (n:=n) (by rw [audit_original_graph_fold_walk_degree,audit_original_graph_fold_walk_degree,h]) := by
  rw [collapse,collapse,twist_map,audit_original_graph_fold_slot F H,audit_original_graph_fold_preserves_mul F]
  exact congrArg₂ twist (by rw [audit_original_graph_fold_walk_degree]) rfl

theorem audit_original_graph_fold_final (H : AuditGraphFoldFits F f g)
    (v : Walk (glue F) b c) (x : ((glue F).hom a b).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    auditGraphFoldHom F a c n (finalFace f v x h) =
      finalFace g (auditGraphFoldWalk F v) (auditGraphFoldHom F a b p x)
        (n:=n) (by rw [audit_original_graph_fold_walk_degree,h]) := by
  rw [finalFace,finalFace,map_neg,twist_map,audit_original_graph_fold_preserves_mul F,H v rfl]
  apply congrArg Neg.neg
  exact congrArg₂ twist (by rw [audit_original_graph_fold_walk_degree]) (mleft _ _ _)

private theorem originalGraphFoldFollowing (H : AuditGraphFoldFits F f g)
    (v : Walk (glue F) b c) (x : ((glue F).hom d b).X p) (w : Walk (glue F) a d)
    (h : v.deg+(p-1+w.deg)+r+1=n) :
    auditGraphFoldHom F a c n (following f v x w h) =
      following g (auditGraphFoldWalk F v) (auditGraphFoldHom F d b p x)
        (auditGraphFoldWalk F w) (n:=n)
        (by rw [audit_original_graph_fold_walk_degree,audit_original_graph_fold_walk_degree,h]) := by
  cases w with
  | nil => exact audit_original_graph_fold_final F H v x h
  | cons y w => exact audit_original_graph_fold_collapse F H v x y w h

theorem audit_original_graph_fold_scan (H : AuditGraphFoldFits F f g)
    (v : Walk (glue F) b c) (w : Walk (glue F) a b) (h : v.deg+w.deg+r+1=n) :
    auditGraphFoldHom F a c n (scan f v w h) =
      scan g (auditGraphFoldWalk F v) (auditGraphFoldWalk F w) (n:=n)
        (by rw [audit_original_graph_fold_walk_degree,audit_original_graph_fold_walk_degree,h]) := by
  induction w with
  | nil => rw [scan_nil,map_zero]; rfl
  | @cons i j t x w ih =>
    change auditGraphFoldHom F a c n (scan f v (.cons x w) h) =
      scan g (auditGraphFoldWalk F v) (.cons (auditGraphFoldHom F i j t x) (auditGraphFoldWalk F w))
        (n:=n) _
    rw [scan_cons,scan_cons,map_add,map_add,audit_original_graph_fold_inside F H,
      originalGraphFoldFollowing F H,ih]
    exact congrArg (_+·) (scan_congr _ _ (audit_original_graph_fold_walk_append F _ _))

theorem audit_original_graph_fold_rhs (H : AuditGraphFoldFits F f g)
    (w : Walk (glue F) a b) (h : w.deg+r+1=n) :
    auditGraphFoldHom F a b n (rhs f w h) =
      rhs g (auditGraphFoldWalk F w) (n:=n) (by rw [audit_original_graph_fold_walk_degree,h]) := by
  rw [rhs,rhs,map_add,audit_original_graph_fold_front F H,audit_original_graph_fold_scan F H]
  rfl

theorem audit_original_graph_fold_closed_reflect (H : AuditGraphFoldFits F f g)
    (hF : ∀ x y p, Function.Injective (F.push x y p)) (hg : Closed g) : Closed f := by
  intro a b n w h
  apply audit_original_graph_fold_hom_injective F hF a b (n+1)
  rw [audit_original_graph_fold_preserves_d F,H w h,audit_original_graph_fold_rhs F H,hg]

#print axioms audit_original_graph_fold_front
#print axioms audit_original_graph_fold_inside
#print axioms audit_original_graph_fold_collapse
#print axioms audit_original_graph_fold_final
#print axioms audit_original_graph_fold_scan
#print axioms audit_original_graph_fold_rhs
#print axioms audit_original_graph_fold_closed_reflect
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
