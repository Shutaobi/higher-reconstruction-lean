import HigherReconstruction.DiagonalWalkDegree
import HigherReconstruction.DiagonalGraphSeam

/-!
# Actual triangular-graph seam: two collapse terms at one letter

Moving the same graph seam across one homogeneous left arrow
produces the same composite arrow after the original functor map.
At the cochain level the two signed middle faces differ by exactly
the sign of the crossed arrow; no homotopy over longer words or
global Hochschild comparison is assumed.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {p r n : ℤ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 6700

theorem audit_graph_seam_two_products (a : (L.hom x y).X p) :
    (glue F).m (a:=.inr (F.obj x)) (b:=.inl x) (c:=.inl y) (add_zero p) a (seam F x).val =
    (glue F).m (a:=.inr (F.obj x)) (b:=.inr (F.obj y)) (c:=.inl y)
      (zero_add p) (seam F y).val (F.push x y p a) := by
  change M.m (add_zero p) (F.push x y p a) (M.id (F.obj x)) =
    M.m (zero_add p) (M.id (F.obj y)) (F.push x y p a)
  exact (M.unit (F.push x y p a)).2.trans (M.unit (F.push x y p a)).1.symm

private theorem seamCollapseAtDegree (f : TermsAt (glue F) r)
    {a b c : S ⊕ T} {p₁ p₂ j : ℤ}
    (x : ((glue F).hom b c).X p₁) (y : ((glue F).hom a b).X p₂)
    (e : p₁+p₂=j) (h : 0+(p₁-1+(p₂-1+0))+r+1=n) :
    collapse f (.nil c) x y (.nil a) h =
      twist (r+(p₁-1))
        (f (.cons ((glue F).m e x y) (.nil a)) (n:=n) (by rw [deg_cons,deg_nil]; omega)) := by
  subst j
  change twist (0+r+(p₁-1)) (f (.cons ((glue F).m rfl x y) (.nil a)) (n:=n) _) =
    twist (r+(p₁-1)) (f (.cons ((glue F).m rfl x y) (.nil a)) (n:=n) _)
  rw [zero_add]

theorem audit_graph_seam_two_signed_collapse (f : TermsAt (glue F) r)
    (a : (L.hom x y).X p) (h : (p-1)+(-1)+r+1=n) :
    collapse (L:=glue F) f (.nil (.inl y)) ((left F).push x y p a)
        (seam F x).val (Walk.nil (L:=glue F) (.inr (F.obj x)))
        (n:=n) (by simp only [deg_nil]; omega) =
      twist p (collapse (L:=glue F) f (.nil (.inl y)) (seam F y).val ((right F).push _ _ p (F.push x y p a))
        (Walk.nil (L:=glue F) (.inr (F.obj x))) (n:=n) (by simp only [deg_nil]; omega)) := by
  let A : ((glue F).hom (.inr (F.obj x)) (.inl y)).X p :=
    (glue F).m (a:=.inr (F.obj x)) (b:=.inl x) (c:=.inl y) (add_zero p) a (seam F x).val
  let B : ((glue F).hom (.inr (F.obj x)) (.inl y)).X p :=
    (glue F).m (a:=.inr (F.obj x)) (b:=.inr (F.obj y)) (c:=.inl y)
      (zero_add p) (seam F y).val (F.push x y p a)
  have he : A=B := audit_graph_seam_two_products F a
  have hl : 0+(p-1+(0-1+0))+r+1=n := by omega
  have hr : 0+(0-1+(p-1+0))+r+1=n := by omega
  have eq : f (.cons (L:=glue F) A (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=n) (by rw [deg_cons,deg_nil]; omega) =
      f (.cons (L:=glue F) B (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=n) (by rw [deg_cons,deg_nil]; omega) :=
    term_congr f (congrArg
      (fun z : ((glue F).hom (.inr (F.obj x)) (.inl y)).X p =>
        Walk.cons (L:=glue F) z (Walk.nil (L:=glue F) (.inr (F.obj x)))) he)
  have HL :
      collapse (L:=glue F) f (.nil (.inl y)) ((left F).push x y p a) (seam F x).val
        (Walk.nil (L:=glue F) (.inr (F.obj x))) (n:=n) hl =
        twist (r+(p-1)) (f (.cons (L:=glue F) A (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=n)
          (by rw [deg_cons,deg_nil]; omega)) :=
    seamCollapseAtDegree F f ((left F).push x y p a) (seam F x).val (add_zero p) hl
  have HR :
      collapse (L:=glue F) f (.nil (.inl y)) (seam F y).val ((right F).push _ _ p (F.push x y p a))
        (Walk.nil (L:=glue F) (.inr (F.obj x))) (n:=n) hr =
        twist (r+(0-1)) (f (.cons (L:=glue F) B (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=n)
          (by rw [deg_cons,deg_nil]; omega)) :=
    seamCollapseAtDegree F f (seam F y).val ((right F).push _ _ p (F.push x y p a)) (zero_add p) hr
  rw [HL,HR]
  change twist (r+(p-1)) (f (.cons (L:=glue F) A (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=n) _) =
    twist p (twist (r+(0-1)) (f (.cons (L:=glue F) B (Walk.nil (L:=glue F) (.inr (F.obj x)))) (n:=n) _))
  rw [eq]
  unfold twist
  split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl

#print axioms audit_graph_seam_two_products
#print axioms audit_graph_seam_two_signed_collapse
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
