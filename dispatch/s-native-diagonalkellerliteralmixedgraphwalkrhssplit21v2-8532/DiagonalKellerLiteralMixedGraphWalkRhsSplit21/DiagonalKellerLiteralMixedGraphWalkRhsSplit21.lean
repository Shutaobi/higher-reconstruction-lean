import HigherReconstruction.DiagonalKellerWalkScanPrefix21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! Read the entire native graph RHS at the one-P_F word. The initial
outer face, every A-prefix slot, the actual mixed derivative and its
following face, and every remaining B-suffix slot occur in order.
No ordinary tensor or derived linearization is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraphWalk_rhs_split21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg + (p-1+(u.map (right F)).deg) + r+1=n) :
    let C := ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n
    rhs f (literalMixedGraphWalk21 F v z u)
        (by simpa only [literalMixedGraphWalk21,deg_append,deg_cons] using h) =
      (show C from front f (literalMixedGraphWalk21 F v z u)
        (by simpa only [literalMixedGraphWalk21,deg_append,deg_cons] using h)) +
      ((show C from ordinaryWalkScanPrefix21 f (.nil (Sum.inl a₁)) (v.map (left F))
          (cons z (u.map (right F))) (by simpa only [deg_nil,zero_add,deg_cons] using h)) +
        ((show C from -twist (v.deg+r)
            (f (literalMixedGraphWalk21 F v ((M.hom b (F.obj a)).d p z) u) (n:=n)
              (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega))) +
          (show C from following f (v.map (left F)) z (u.map (right F)) h) +
          (show C from scan f ((v.map (left F)).append (cons z (.nil (Sum.inr b)))) (u.map (right F))
            (by simpa only [deg_append,deg_cons,deg_nil,add_zero,add_assoc] using h)))) := by
  intro C
  have hs := ordinaryWalk_scan_append_split21 (n:=n) f
    (.nil (Sum.inl a₁)) (v.map (left F)) (cons z (u.map (right F)))
    (by simpa only [deg_nil,zero_add,deg_cons] using h)
  simp only [append_nil] at hs
  rw [scan_cons,literalMixedGraphWalk_inside21] at hs
  unfold rhs
  exact congrArg
    (fun w : C => front f (literalMixedGraphWalk21 F v z u)
      (by simpa only [literalMixedGraphWalk21,deg_append,deg_cons] using h) + w) hs

#print axioms literalMixedGraphWalk_rhs_split21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
