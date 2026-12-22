import HigherReconstruction.DiagonalKellerNativeTensorDOnWalk21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkRhsSplit21

/-! Full signed differential on a genuine native Hochschild tensor
coefficient with one P_F letter. The input is the old shape and tuple
of the same graph word, with arbitrary original A- and B-parts.
All scan terms come from the established signed Walk operator. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraph_nativeTensorDiff21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : multilinearTerms31 (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg + (p-1+(u.map (right F)).deg) + r=n) :
    let W := literalMixedGraphWalk21 F v z u
    let P := nativeHochShapeOf31 W
    let A := nativeHochValues31 W
    let C := ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X (n+1)
    let f₀ : TermsAt (glue F) r := rawCoeff31 f.val
    let hW : W.deg+r=n := by simpa only [W,literalMixedGraphWalk21,deg_append,deg_cons] using h
    let hR : (v.map (left F)).deg + (p-1+(u.map (right F)).deg) + r+1=n+1 :=
      congrArg (·+1) h
    let e : nativeHochDeg31 P+(r+1)=n+1 :=
      (congrArg (fun j : ℤ => j+(r+1)) (nativeHochShapeOf_degree21 W)).trans
        ((add_assoc W.deg r 1).symm.trans (congrArg (·+1) hW))
    (Eq.ndrec (motive:=fun j : ℤ => ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X j)
      (((nativeHochActualTensorCochain31 (glue F)).d r (nativeHochActualTensorLinear31 (glue F) r f))
        (Sum.inr b₀) (Sum.inl a₁) P (nativeHochPureTensor31 P A)) e) =
      (show C from ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).d n (f₀ W hW)) -
        ((show C from front f₀ W (congrArg (·+1) hW)) +
          ((show C from ordinaryWalkScanPrefix21 f₀ (.nil (Sum.inl a₁)) (v.map (left F))
              (cons z (u.map (right F))) (by simpa only [deg_nil,zero_add,deg_cons] using hR)) +
            ((show C from -twist (v.deg+r)
                (f₀ (literalMixedGraphWalk21 F v ((M.hom b (F.obj a)).d p z) u) (n:=n+1)
                  (by
                    rw [literalMixedGraphWalk_degree21]
                    have hBase := h
                    rw [deg_map,deg_map] at hBase
                    omega))) +
              (show C from following f₀ (v.map (left F)) z (u.map (right F)) hR) +
              (show C from scan f₀ ((v.map (left F)).append (cons z (.nil (Sum.inr b)))) (u.map (right F))
                (by simpa only [deg_append,deg_cons,deg_nil,add_zero,add_assoc] using hR))))) := by
  intro W P A C f₀ hW hR e
  exact (nativeHochActualTensorD_onWalk21 f W hW).trans
    (congrArg
      (fun q : C => ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).d n (f₀ W hW) - q)
      (literalMixedGraphWalk_rhs_split21 F f₀ v z u hR))

#print axioms literalMixedGraph_nativeTensorDiff21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
