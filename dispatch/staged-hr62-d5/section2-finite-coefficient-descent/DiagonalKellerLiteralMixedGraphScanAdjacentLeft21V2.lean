import HigherReconstruction.DiagonalKellerWalkScanPrefix21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! In the full native scan, the last A-arrow touches the original
mixed letter. Arbitrarily many earlier A-arrows and remaining B-arrows
are retained on their actual sides. The prefix scan sees the true
remaining tail, and the displayed cross term is the real following
contribution of the last A-arrow, not a formal replacement sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraphScan_adjacentLeft21 {a₀ a₁ a₂ : S} {b₀ b : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a₁ a₂)
    (x : (L.hom a₀ a₁).X p) (z : (M.hom b (F.obj a₀)).X q) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    let C := ((glue F).hom (Sum.inr b₀) (Sum.inl a₂)).X n
    let v' := v.map (left F)
    let u' := u.map (right F)
    let x' := (left F).push a₀ a₁ p x
    let z' := Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b) (z:=Sum.inl a₀) (p:=q) z u'
    let tail := Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p) x' z'
    scan (n:=n) f (.nil (Sum.inl a₂)) (v'.append tail)
        (by simpa only [v',u',z',tail,Walk.deg_nil,Walk.deg_append,Walk.deg_cons,zero_add] using h) =
      (show C from ordinaryWalkScanPrefix21 (n:=n) f (.nil (Sum.inl a₂)) v' tail
        (by simpa only [v',u',z',tail,Walk.deg_nil,Walk.deg_cons,zero_add] using h)) +
      ((show C from inside (n:=n) f v' x' z'
          (by simpa only [v',u',z',Walk.deg_cons] using h)) +
        (show C from twist (v.deg+r+(p-1))
          (f (literalMixedGraphWalk21 F v (M.m (rfl : p+q=p+q) (F.push a₀ a₁ p x) z) u)
            (n:=n) (by rw [literalMixedGraphWalk_degree21]; rw [Walk.deg_map,Walk.deg_map] at h; omega))) +
        (show C from scan (n:=n) f (v'.append (Walk.cons (L:=glue F) x' (.nil (Sum.inl a₀)))) z'
          (by simpa only [v',u',z',Walk.deg_append,Walk.deg_nil,Walk.deg_cons,add_zero,add_assoc] using h))) := by
  intro C v' u' x' z' tail
  have hs := ordinaryWalk_scan_append_split21 (n:=n) f (.nil (Sum.inl a₂)) (v.map (left F))
    (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inl a₀) (z:=Sum.inl a₁) (p:=p)
      ((left F).push a₀ a₁ p x)
      (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b) (z:=Sum.inl a₀) (p:=q)
        z (u.map (right F))))
    (by simpa only [Walk.deg_nil,Walk.deg_cons,zero_add] using h)
  simp only [Walk.append_nil] at hs
  rw [Walk.scan_cons, Walk.following_cons, literalMixedGraphWalk_collapseLeft21 F f v x z u h] at hs
  exact hs

#print axioms literalMixedGraphScan_adjacentLeft21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
