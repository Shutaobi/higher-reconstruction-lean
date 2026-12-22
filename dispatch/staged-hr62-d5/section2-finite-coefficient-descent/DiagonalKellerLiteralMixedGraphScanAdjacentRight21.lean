import HigherReconstruction.DiagonalKellerWalkScanPrefix21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! The complete native scan through a mixed letter followed by a real
B-neighbor. The old scan before the mixed letter sees the entire original
tail. The remainder after the mixed letter still sees that B-neighbor
as its first input, and the intervening face is the actual P_F right action. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraphScan_adjacentRight21 {a a₁ : S} {b₀ b₁ b₂ : T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b₂ (F.obj a)).X p) (y : (M.hom b₁ b₂).X q) (u : Walk M b₀ b₁)
    (h : (v.map (left F)).deg+(p-1+(q-1+(u.map (right F)).deg))+r+1=n) :
    let C := ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n
    let v' := v.map (left F)
    let u' := u.map (right F)
    let y' := (right F).push b₁ b₂ q y
    let tailB := Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₁) (z:=Sum.inr b₂) (p:=q)
      y' u'
    let tail := Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₂) (z:=Sum.inl a) (p:=p)
      z tailB
    scan (n:=n) f (.nil (Sum.inl a₁)) (v'.append tail)
        (by simpa only [v',u',tailB,tail,Walk.deg_nil,Walk.deg_append,Walk.deg_cons,zero_add] using h) =
      (show C from ordinaryWalkScanPrefix21 (n:=n) f (.nil (Sum.inl a₁)) v' tail
        (by simpa only [v',u',tailB,tail,Walk.deg_nil,Walk.deg_cons,zero_add] using h)) +
      ((show C from inside (n:=n) f v' z tailB
          (by simpa only [v',u',tailB,Walk.deg_cons] using h)) +
        (show C from twist (v.deg+r+(p-1))
          (f (literalMixedGraphWalk21 F v (M.m (rfl : p+q=p+q) z y) u) (n:=n)
            (by rw [literalMixedGraphWalk_degree21]; rw [Walk.deg_map,Walk.deg_map] at h; omega))) +
        (show C from scan (n:=n) f
          (v'.append (Walk.cons (L:=glue F) (y:=Sum.inr b₂) (z:=Sum.inl a)
            (p:=p) z (.nil (Sum.inr b₂)))) tailB
          (by simpa only [v',u',tailB,Walk.deg_append,Walk.deg_nil,Walk.deg_cons,add_zero,add_assoc] using h))) := by
  intro C v' u' y' tailB tail
  have hs := ordinaryWalk_scan_append_split21 (n:=n) f (.nil (Sum.inl a₁)) (v.map (left F))
    (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₂) (z:=Sum.inl a) (p:=p) z
      (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b₁) (z:=Sum.inr b₂) (p:=q)
        ((right F).push b₁ b₂ q y) (u.map (right F))))
    (by simpa only [Walk.deg_nil,Walk.deg_cons,zero_add] using h)
  simp only [Walk.append_nil] at hs
  rw [Walk.scan_cons, Walk.following_cons, literalMixedGraphWalk_collapseRight21 F f v z y u h] at hs
  exact hs

#print axioms literalMixedGraphScan_adjacentRight21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
