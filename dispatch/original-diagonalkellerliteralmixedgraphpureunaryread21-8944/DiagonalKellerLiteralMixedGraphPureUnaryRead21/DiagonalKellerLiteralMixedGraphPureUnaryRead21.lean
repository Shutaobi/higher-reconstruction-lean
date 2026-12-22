import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureLeftMerge21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureRightMerge21

/-! Native unary reads at a selected pure side slot of a literal
one-P word. The original inside uses exactly the corresponding
Table hom differential. The already checked append maps keep every
other letter and the original mixed coefficient's endpoints. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraph_insidePureA21 {c a₀ a₁ a₂ : S} {b₀ b : T} {p m r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a₁ a₂) (x : (L.hom a₀ a₁).X p)
    (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(literalMixedGraphWalk21 F w z u).deg)+r+1=n) :
    inside f (v.map (left F)) ((left F).push a₀ a₁ p x) (literalMixedGraphWalk21 F w z u) h =
      -twist (v.deg+r)
        (f (literalMixedGraphWalk21 F (v.append (Walk.cons ((L.hom a₀ a₁).d p x) w)) z u)
          (n:=n) (by
            rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
            rw [Walk.deg_map,literalMixedGraphWalk_degree21] at h
            omega)) := by
  let dx : (L.hom a₀ a₁).X (p+1) := (L.hom a₀ a₁).d p x
  have he : (v.map (left F)).append
      (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p+1)
        (((glue F).hom (Sum.inl a₀) (Sum.inl a₁)).d p ((left F).push a₀ a₁ p x))
        (literalMixedGraphWalk21 F w z u)) =
      literalMixedGraphWalk21 F (v.append (Walk.cons dx w)) z u :=
    (literalMixedGraphWalk_appendLeft21 F v (Walk.cons dx w) z u).symm
  unfold Table.Walk.inside Table.Walk.Slot
  simp only [Walk.deg_map]
  exact congrArg (fun a : (M.hom b₀ (F.obj a₂)).X n => -twist (v.deg+r) a) (term_congr f he)

theorem literalMixedGraph_insidePureB21 {a a₁ : S} {b b₀ b₁ b₂ : T} {p m r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁) (z : (M.hom b₂ (F.obj a)).X m)
    (w : Walk M b₁ b₂) (x : (M.hom b₀ b₁).X p) (u : Walk M b b₀)
    (h : (literalMixedGraphWalk21 F v z w).deg+(p-1+(u.map (right F)).deg)+r+1=n) :
    inside f (literalMixedGraphWalk21 F v z w) ((right F).push b₀ b₁ p x) (u.map (right F)) h =
      -twist ((v.deg+(m-1+w.deg))+r)
        (f (literalMixedGraphWalk21 F v z (w.append (Walk.cons ((M.hom b₀ b₁).d p x) u)))
          (n:=n) (by
            rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
            rw [literalMixedGraphWalk_degree21,Walk.deg_map] at h
            omega)) := by
  let dx : (M.hom b₀ b₁).X (p+1) := (M.hom b₀ b₁).d p x
  have he : (literalMixedGraphWalk21 F v z w).append
      (Walk.cons (L:=glue F) (x:=Sum.inr b) (y:=Sum.inr b₀) (z:=Sum.inr b₁) (p:=p+1)
        (((glue F).hom (Sum.inr b₀) (Sum.inr b₁)).d p ((right F).push b₀ b₁ p x)) (u.map (right F))) =
      literalMixedGraphWalk21 F v z (w.append (Walk.cons dx u)) :=
    (literalMixedGraphWalk_appendRight21 F v z w (Walk.cons dx u)).symm
  unfold Table.Walk.inside Table.Walk.Slot
  simp only [literalMixedGraphWalk_degree21]
  exact congrArg (fun a : (M.hom b (F.obj a₁)).X n => -twist ((v.deg+(m-1+w.deg))+r) a)
    (term_congr f he)

#print axioms literalMixedGraph_insidePureA21
#print axioms literalMixedGraph_insidePureB21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
