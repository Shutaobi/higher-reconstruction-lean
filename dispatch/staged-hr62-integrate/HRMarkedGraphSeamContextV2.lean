import HigherReconstruction.HRMarkedGraphSeamTwoCollapse
import HigherReconstruction.DiagonalEnrichedLeibniz

/-!
# Cancel the seam across any actual surrounding words

The matching middle faces are evaluated in the same mixed hom and
on the same cochain; the original signed collapse and actual seam
composition determine the needed signs. No all-word homotopy has
been assumed.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {i j : S ⊕ T} {p r n : ℤ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600

private theorem auditContextCollapseRead (f : TermsAt (glue F) r)
    {a b c : S ⊕ T} {p₁ p₂ q : ℤ} (v : Walk (glue F) c j) (w : Walk (glue F) i a)
    (u₁ : ((glue F).hom b c).X p₁) (u₂ : ((glue F).hom a b).X p₂)
    (e : p₁+p₂=q) (h : v.deg+(p₁-1+(p₂-1+w.deg))+r+1=n) :
    collapse f v u₁ u₂ w h =
      twist (v.deg+r+(p₁-1))
        (Slot f v w (p:=q) (by omega) ((glue F).m e u₁ u₂)) := by
  subst q
  rfl

theorem audit_graph_seam_mixed_collapse_in_context (f : TermsAt (glue F) r)
    (v : Walk (glue F) (.inl y) j) (a : (L.hom x y).X p)
    (w : Walk (glue F) i (.inr (F.obj x)))
    (h : v.deg+(p-1+(0-1+w.deg))+r+1=n) :
    collapse f v ((left F).push x y p a) (seam F x).val w h =
      twist p (collapse f v (seam F y).val
        ((right F).push (F.obj x) (F.obj y) p (F.push x y p a)) w (n:=n) (by omega)) := by
  let A : ((glue F).hom (.inr (F.obj x)) (.inl y)).X p :=
    (glue F).m (a:=.inr (F.obj x)) (b:=.inl x) (c:=.inl y) (add_zero p) a (seam F x).val
  let B : ((glue F).hom (.inr (F.obj x)) (.inl y)).X p :=
    (glue F).m (a:=.inr (F.obj x)) (b:=.inr (F.obj y)) (c:=.inl y)
      (zero_add p) (seam F y).val (F.push x y p a)
  have he : A=B := audit_graph_seam_two_products F a
  have hS : v.deg+(p-1+w.deg)+r=n := by omega
  have HL : collapse f v ((left F).push x y p a) (seam F x).val w h =
      twist (v.deg+r+(p-1)) (Slot f v w hS A) :=
    auditContextCollapseRead F f v w ((left F).push x y p a) (seam F x).val (add_zero p) h
  have HR : collapse f v (seam F y).val ((right F).push (F.obj x) (F.obj y) p (F.push x y p a))
      w (n:=n) (by omega) = twist (v.deg+r+(0-1)) (Slot f v w hS B) :=
    auditContextCollapseRead F f v w (seam F y).val
      ((right F).push (F.obj x) (F.obj y) p (F.push x y p a)) (zero_add p) (by omega)
  rw [HL,HR,he]
  unfold twist
  split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem audit_graph_seam_adjacent_face_cancels (f : TermsAt (glue F) r)
    (v : Walk (glue F) (.inl y) j) (a : (L.hom x y).X p)
    (w : Walk (glue F) i (.inr (F.obj x)))
    (h : v.deg+(p-1+(0-1+w.deg))+r+1=n) :
    -twist (v.deg+(p-1)) (collapse f v ((left F).push x y p a) (seam F x).val w h) +
      -twist v.deg (collapse f v (seam F y).val
        ((right F).push (F.obj x) (F.obj y) p (F.push x y p a)) w (n:=n) (by omega)) = 0 := by
  let R := collapse f v (seam F y).val
    ((right F).push (F.obj x) (F.obj y) p (F.push x y p a)) w (n:=n) (by omega)
  rw [audit_graph_seam_mixed_collapse_in_context F f v a w h]
  change -twist (v.deg+(p-1)) (twist p R) + -twist v.deg R = 0
  have E : twist (v.deg+(p-1)) (twist p R) = -twist v.deg R := by
    unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  rw [E,neg_neg,add_neg_cancel]

theorem audit_graph_seam_unary_face_zero (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk (glue F) (.inl x) j) (w : Walk (glue F) i (.inr (F.obj x)))
    (h : v.deg+(0-1+w.deg)+r+1=n) :
    inside f v (seam F x).val w h=0 := by
  have hd : ((glue F).hom (.inr (F.obj x)) (.inl x)).d 0 (seam F x).val=0 :=
    (seam F x).property
  obtain ⟨e,he⟩ := hf (p:=0+1) (n:=n) v w (by omega)
  unfold inside
  rw [hd,he 0,map_zero,DiagonalEnriched.twist_zero,neg_zero]

#print axioms audit_graph_seam_mixed_collapse_in_context
#print axioms audit_graph_seam_adjacent_face_cancels
#print axioms audit_graph_seam_unary_face_zero
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
