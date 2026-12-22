
import HigherReconstruction.GZJetPathIdeal
import HigherReconstruction.GZJetQuotientAlgebra
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem full_cut_same (n : ℕ) (x : ZeroArray k q) (v : I) (s : List J) (h : s.length ≤ n) :
    full q (extendLinear 0 (JetQuotient.extension pathLength n (JetQuotient.cut pathLength n x))) v s =
      full q (extendLinear 0 x) v s := by
  unfold full
  by_cases hc : q.Composable v s
  · rw [dif_pos hc,dif_pos hc]
    let p : q.Path := ⟨v,s,hc⟩
    change extendLinear 0 (JetQuotient.extension pathLength n (JetQuotient.cut pathLength n x)) p =
      extendLinear 0 x p
    by_cases hp : degree I J q p = 0
    · change (if hh : degree I J q p = 0 then
        JetQuotient.extension pathLength n (JetQuotient.cut pathLength n x) ⟨p,hh⟩ else 0) =
        (if hh : degree I J q p = 0 then x ⟨p,hh⟩ else 0)
      rw [dif_pos hp,dif_pos hp]
      exact dif_pos (show pathLength ⟨p,hp⟩ ≤ n from h)
    · rw [extend_homogeneous 0 _ p hp,extend_homogeneous 0 _ p hp]
  · rw [dif_neg hc,dif_neg hc]

theorem path_cut_mul (n : ℕ) :
    JetQuotient.Compatible (pathLength (q:=q)) (zeroBilin (k:=k) (q:=q)) n := by
  intro x y
  funext p
  change zeroMul
    (JetQuotient.extension pathLength n (JetQuotient.cut pathLength n x))
    (JetQuotient.extension pathLength n (JetQuotient.cut pathLength n y)) p.val = zeroMul x y p.val
  unfold zeroMul
  change CompletedPathProduct.mul q _ _ p.val.val.start p.val.val.arrows =
    CompletedPathProduct.mul q _ _ p.val.val.start p.val.val.arrows
  apply CompletedPathProduct.sumCuts_congr
  intro l r e
  have h := p.property
  change p.val.val.arrows.length ≤ n at h
  rw [←e,List.length_append] at h
  rw [full_cut_same _ _ _ _ (by omega),full_cut_same _ _ _ _ (by omega)]

def h0JetAlg (E : CoefficientDifferential (k:=k) q) :
    (hZeroAlgebra E).T ≃ₐ[k]
      (JetQuotient.limitBilin pathLength zeroBilin (boundaryIdeal E) path_cut_mul).carrier.T :=
  JetQuotient.compareAlg _ _ (boundaryIdeal E) path_cut_mul (boundaryZero_closed E)

variable [Fintype I] [Fintype J]

theorem h0JetAlg_topology (E : CoefficientDifferential (k:=k) q) :
    (@Homeomorph.toEquiv _ _ (JetQuotient.quotientTopology (boundariesZero E))
        (JetQuotient.limitTopology pathLength (boundariesZero E)) (h0JetHomeomorph E)) =
      (h0JetAlg E).toEquiv := rfl

#print axioms path_cut_mul
#print axioms h0JetAlg
#print axioms h0JetAlg_topology
end HigherReconstruction.PCDual.GZ.Literal

