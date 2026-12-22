import HigherReconstruction.HHFiniteDual

/-!
# Right versus left Ext, TeX lines 1762–1775

After identifying each evaluated, normalized bar with its Ext by the
standard Q-bar-resolution theorem, the middle isomorphism is the
constructed reversal of the actual differential with transposed values.
Neither equality of dimensions nor finiteness of right Ext is an input.
The stronger direct version uses Q itself, with no second choice of
minimal model. We also give the formulation via Eq. (4.2) on both sides.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open BarTriangular HHBarMap
noncomputable section
variable {k A B C R S T E F : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [FiniteDimensional k T]
  (U : RightAct k R S) (W : RightAct k R T) (M : Model k A R)

def barOpposite (p : ℤ) :
    BarH U W M p ≃ₗ[k] BarH (dualAct W) (dualAct U) (model M) p :=
  (linearEvalH U W M p).symm.trans
    (((dualSwap U W).comparison M p).trans (linearEvalH (dualAct W) (dualAct U) (model M) p))

/-- E = Ext_Q^p(S,T), F = Ext_{Q^op}^p(T^∨,S^∨); p is the actual degree. -/
def extOpposite (p : ℤ) (right : BarH U W M p ≃ₗ[k] E)
    (left : BarH (dualAct W) (dualAct U) (model M) p ≃ₗ[k] F) : E ≃ₗ[k] F :=
  right.symm.trans ((barOpposite U W M p).trans left)

theorem extOpposite_on_hh (p : ℤ) (right : BarH U W M p ≃ₗ[k] E)
    (left : BarH (dualAct W) (dualAct U) (model M) p ≃ₗ[k] F)
    (x : HH M (homActions U W) p) :
    extOpposite U W M p right left (right (linearEvalH U W M p x)) =
      left (linearEvalH (dualAct W) (dualAct U) (model M) p
        (((dualSwap U W).chain M).onH (p-1) x)) := by
  simp only [extOpposite, barOpposite, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem finite_right_of_left [Module.Finite k F] (p : ℤ) (right : BarH U W M p ≃ₗ[k] E)
    (left : BarH (dualAct W) (dualAct U) (model M) p ≃ₗ[k] F) :
    Module.Finite k E :=
  Module.Finite.equiv (extOpposite U W M p right left).symm

theorem finrank_right_left (p : ℤ) (right : BarH U W M p ≃ₗ[k] E)
    (left : BarH (dualAct W) (dualAct U) (model M) p ≃ₗ[k] F) :
    Module.finrank k E = Module.finrank k F :=
  (extOpposite U W M p right left).finrank_eq

/-- Version factoring through Eq. (4.2) twice. The two supplied morphisms
are strictly unital minimal-model maps, not cohomology comparisons. -/
def extViaMinimal {M : Model k A R} {N : Model k B R} {L : Model k C Rᵐᵒᵖ}
    (t : Transition M N) (t' : Transition (model M) L)
    (hm : M.d₁ = 0)
    (hq : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (hq' : Function.Bijective (Unary.onH ((model M).d₁_unary L t'.amap)))
    (p : ℤ) (right : BarH U W N p ≃ₗ[k] E)
    (left : BarH (dualAct W) (dualAct U) L p ≃ₗ[k] F) : E ≃ₗ[k] F := by
  have m' : (model M).d₁ = 0 := by
    apply Word.letter_ext
    intro a
    rw [Model.d₁, unary_single]
    change opOps M.g M.m [a] = 0
    rw [op_unary, ← unary_single M.m a]
    exact LinearMap.congr_fun hm _
  exact (eq42Linear U W t hm hq p right).symm.trans
    (((dualSwap U W).comparison M p).trans
      (eq42Linear (dualAct W) (dualAct U) t' m' hq' p left))

end
end HigherReconstruction.HHArityCone.Opposite
