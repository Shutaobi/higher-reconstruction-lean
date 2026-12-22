import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! A purely B-side adjacent merge after the original mixed letter.
The processed prefix already contains the actual P_F letter and can
include any preceding B-word. Its full suspended degree, including
that letter, is kept in the native collapse sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraphWalk_appendRight21 {a a₁ : S} {b₀ b₁ b₂ : T} {m : ℤ}
    (v : Walk L a a₁) (z : (M.hom b₂ (F.obj a)).X m)
    (w : Walk M b₁ b₂) (u : Walk M b₀ b₁) :
    literalMixedGraphWalk21 F v z (w.append u) =
      (literalMixedGraphWalk21 F v z w).append (u.map (right F)) := by
  induction v with
  | nil =>
    simp only [literalMixedGraphWalk21,Walk.map_nil,Walk.append_nil,Walk.append_cons,Walk.map_append]
  | cons x v ih =>
    simpa only [literalMixedGraphWalk21,Walk.map_cons,Walk.append_cons] using
      congrArg (fun v' => Walk.cons (L:=glue F) ((left F).push _ _ _ x) v') ih

theorem literalMixedGraphWalk_pureRightMerge_degree21 {a a₁ : S}
    {b b₀ b₁ b₂ b₃ : T} {p q m : ℤ}
    (v : Walk L a a₁) (z : (M.hom b₃ (F.obj a)).X m) (w : Walk M b₂ b₃)
    (x : (M.hom b₁ b₂).X p) (y : (M.hom b₀ b₁).X q) (u : Walk M b b₀) :
    (literalMixedGraphWalk21 F v z (w.append (Walk.cons (M.m (rfl : p+q=p+q) x y) u))).deg =
      (literalMixedGraphWalk21 F v z (w.append (Walk.cons x (Walk.cons y u)))).deg + 1 := by
  simp only [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
  omega

private theorem literalMixedGraphWalk_pureRightMerge_target21 {a a₁ : S}
    {b b₀ b₁ b₂ b₃ : T} {p q m : ℤ}
    (v : Walk L a a₁) (z : (M.hom b₃ (F.obj a)).X m) (w : Walk M b₂ b₃)
    (x : (M.hom b₁ b₂).X p) (y : (M.hom b₀ b₁).X q) (u : Walk M b b₀) :
    (literalMixedGraphWalk21 F v z w).append
      (Walk.cons (L:=glue F) (x:=Sum.inr b) (y:=Sum.inr b₀) (z:=Sum.inr b₂) (p:=p+q)
        ((glue F).m (rfl : p+q=p+q) ((right F).push b₁ b₂ p x) ((right F).push b₀ b₁ q y))
        (u.map (right F))) =
      literalMixedGraphWalk21 F v z (w.append (Walk.cons (M.m (rfl : p+q=p+q) x y) u)) := by
  have hc :
      (Walk.cons (M.m (rfl : p+q=p+q) x y) u).map (right F) =
        Walk.cons (L:=glue F) (x:=Sum.inr b) (y:=Sum.inr b₀) (z:=Sum.inr b₂) (p:=p+q)
          ((right F).push b₀ b₂ (p+q) (M.m (rfl : p+q=p+q) x y)) (u.map (right F)) :=
    rfl
  have hm : (right F).push b₀ b₂ (p+q) (M.m (rfl : p+q=p+q) x y) =
      (glue F).m (rfl : p+q=p+q) ((right F).push b₁ b₂ p x) ((right F).push b₀ b₁ q y) :=
    Table.Graph.map_mul (right F) (rfl : p+q=p+q) x y
  have he := congrArg
    (fun a : ((glue F).hom (Sum.inr b₀) (Sum.inr b₂)).X (p+q) =>
      Walk.cons (L:=glue F) (x:=Sum.inr b) (y:=Sum.inr b₀) (z:=Sum.inr b₂) (p:=p+q)
        a (u.map (right F))) hm
  exact ((literalMixedGraphWalk_appendRight21 F v z w (Walk.cons (M.m (rfl : p+q=p+q) x y) u)).trans
    (congrArg ((literalMixedGraphWalk21 F v z w).append) (hc.trans he))).symm

theorem literalMixedGraphWalk_collapsePureRight21 {a a₁ : S}
    {b b₀ b₁ b₂ b₃ : T} {p q m r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁) (z : (M.hom b₃ (F.obj a)).X m)
    (w : Walk M b₂ b₃) (x : (M.hom b₁ b₂).X p) (y : (M.hom b₀ b₁).X q)
    (u : Walk M b b₀)
    (h : (literalMixedGraphWalk21 F v z w).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    collapse f (literalMixedGraphWalk21 F v z w)
        ((right F).push b₁ b₂ p x) ((right F).push b₀ b₁ q y) (u.map (right F)) h =
      twist ((v.deg+(m-1+w.deg))+r+(p-1))
        (f (literalMixedGraphWalk21 F v z (w.append (Walk.cons (M.m (rfl : p+q=p+q) x y) u)))
          (n:=n) (by
            rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
            rw [literalMixedGraphWalk_degree21,Walk.deg_map] at h
            omega)) := by
  unfold Table.Walk.collapse Table.Walk.Slot
  simp only [literalMixedGraphWalk_degree21]
  exact congrArg (twist ((v.deg+(m-1+w.deg))+r+(p-1)))
    (term_congr f (literalMixedGraphWalk_pureRightMerge_target21 F v z w x y u))

#print axioms literalMixedGraphWalk_appendRight21
#print axioms literalMixedGraphWalk_pureRightMerge_degree21
#print axioms literalMixedGraphWalk_collapsePureRight21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
