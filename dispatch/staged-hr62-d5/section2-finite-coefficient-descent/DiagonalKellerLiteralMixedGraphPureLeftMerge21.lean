import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! A purely A-side adjacent merge before the literal mixed letter.
Both remaining native words on the two sides of that A-pair can have
arbitrary length. The merge leaves the P_F slot and B word untouched,
and increases the suspended word degree by one. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraphWalk_appendLeft21 {c a₀ a₁ : S} {b₀ b : T} {m : ℤ}
    (v : Walk L a₀ a₁) (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m)
    (u : Walk M b₀ b) :
    literalMixedGraphWalk21 F (v.append w) z u =
      (v.map (left F)).append (literalMixedGraphWalk21 F w z u) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    simpa only [literalMixedGraphWalk21,Walk.append_cons,Walk.map_cons] using
      congrArg (fun v' => Walk.cons (L:=glue F) ((left F).push _ _ _ x) v') ih

theorem literalMixedGraphWalk_pureLeftMerge_degree21 {c a₀ a₁ a₂ a₃ : S} {b₀ b : T} {p q m : ℤ}
    (v : Walk L a₂ a₃) (x : (L.hom a₁ a₂).X p) (y : (L.hom a₀ a₁).X q)
    (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m) (u : Walk M b₀ b) :
    (literalMixedGraphWalk21 F (v.append (Walk.cons (L.m (rfl : p+q=p+q) x y) w)) z u).deg =
      (literalMixedGraphWalk21 F (v.append (Walk.cons x (Walk.cons y w))) z u).deg + 1 := by
  simp only [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
  omega

private theorem literalMixedGraphWalk_pureLeftMerge_target21 {c a₀ a₁ a₂ a₃ : S}
    {b₀ b : T} {p q m : ℤ}
    (v : Walk L a₂ a₃) (x : (L.hom a₁ a₂).X p) (y : (L.hom a₀ a₁).X q)
    (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m) (u : Walk M b₀ b) :
    (v.map (left F)).append (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₂)
      ((glue F).m (rfl : p+q=p+q) ((left F).push a₁ a₂ p x) ((left F).push a₀ a₁ q y))
        (literalMixedGraphWalk21 F w z u)) =
      literalMixedGraphWalk21 F (v.append (Walk.cons (L.m (rfl : p+q=p+q) x y) w)) z u := by
  have hc :
      literalMixedGraphWalk21 F (Walk.cons (L.m (rfl : p+q=p+q) x y) w) z u =
        Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₂)
          ((left F).push a₀ a₂ (p+q) (L.m (rfl : p+q=p+q) x y)) (literalMixedGraphWalk21 F w z u) :=
    rfl
  have hm : (left F).push a₀ a₂ (p+q) (L.m (rfl : p+q=p+q) x y) =
      (glue F).m (rfl : p+q=p+q) ((left F).push a₁ a₂ p x) ((left F).push a₀ a₁ q y) :=
    Table.Graph.map_mul (left F) (rfl : p+q=p+q) x y
  have he := congrArg
    (fun a : ((glue F).hom (Sum.inl a₀) (Sum.inl a₂)).X (p+q) =>
      Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₂)
        a (literalMixedGraphWalk21 F w z u)) hm
  exact ((literalMixedGraphWalk_appendLeft21 F v (Walk.cons (L.m (rfl : p+q=p+q) x y) w)
    z u).trans (congrArg ((v.map (left F)).append) (hc.trans he))).symm

theorem literalMixedGraphWalk_collapsePureLeft21 {c a₀ a₁ a₂ a₃ : S}
    {b₀ b : T} {p q m r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a₂ a₃)
    (x : (L.hom a₁ a₂).X p) (y : (L.hom a₀ a₁).X q)
    (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(q-1+(literalMixedGraphWalk21 F w z u).deg))+r+1=n) :
    collapse f (v.map (left F)) ((left F).push a₁ a₂ p x) ((left F).push a₀ a₁ q y)
        (literalMixedGraphWalk21 F w z u) h =
      twist (v.deg+r+(p-1))
        (f (literalMixedGraphWalk21 F (v.append (Walk.cons (L.m (rfl : p+q=p+q) x y) w)) z u)
          (n:=n) (by
            rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
            rw [Walk.deg_map,literalMixedGraphWalk_degree21] at h
            omega)) := by
  unfold Table.Walk.collapse Table.Walk.Slot
  simp only [Walk.deg_map]
  exact congrArg (twist (v.deg+r+(p-1)))
    (term_congr f (literalMixedGraphWalk_pureLeftMerge_target21 F v x y w z u))

#print axioms literalMixedGraphWalk_appendLeft21
#print axioms literalMixedGraphWalk_pureLeftMerge_degree21
#print axioms literalMixedGraphWalk_collapsePureLeft21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
