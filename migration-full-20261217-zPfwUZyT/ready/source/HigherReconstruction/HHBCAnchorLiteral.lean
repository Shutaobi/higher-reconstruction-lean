import HigherReconstruction.HHBCAnchorEdge
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation HHBarMap COS
universe u
variable {k : Type u} [Field k] {X Y : AlgebraDG k} {I J : Type u}
  (e : Edge X Y) (a : Letters k I ≃ₗ[k] X.T) (b : Letters k J ≃ₗ[k] Y.T)

def strictEdge : List I → Letters k J
  | [i] => b.symm (e.f.alg (a (Finsupp.single i 1)))
  | _ => 0

theorem strictEdge_strict {uI : I} {uJ : J}
    (ha : a (Finsupp.single uI 1) = 1) (hb : b (Finsupp.single uJ 1) = 1) :
    Strict uI uJ (strictEdge e a b) := by
  constructor
  · change b.symm (e.f.alg (a (Finsupp.single uI 1))) = _
    rw [ha,map_one,← hb,LinearEquiv.symm_apply_apply]
  · intro w _ h
    unfold strictEdge
    split <;> simp_all

theorem strictEdge_first :
    unary (strictEdge e a b) = b.symm.toLinearMap.comp (e.f.alg.toLinearMap.comp a.toLinearMap) := by
  apply Finsupp.lhom_ext
  intro i r
  rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,map_smul,map_smul]
  congr 1
  exact unary_single _ _
#print axioms strictEdge_strict
#print axioms strictEdge_first
end HigherReconstruction.HHPrimitive.Anchor
end
