import HigherReconstruction.HHCOSWindow

/-!
# Identify the endpoints with the prescribed concrete DGSide cuts

The middle construction was basis-free. At the two endpoints compare
it to the manuscript's actual quotient projection. No choice of an
automorphism of a truncated cohomology group is permitted.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k S Q J R Q₁ J₁ : Type u} [Field k] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring R] [Algebra k R] [Ring Q₁] [Algebra k Q₁]
  {U : Model k J S} {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}


variable (P : DGSide U Q) (c : ℤ)

theorem side_nonpositive : (side P).Nonpositive := fun _ hi => P.nonpositive hi

theorem incl_side : (side P).incl.QuasiIso :=
  (side P).incl_quasi_iff.mpr ((side P).connective_of_nonpositive (side_nonpositive P))

theorem truncated_low (i : ℤ) (h : i < c) : (truncated P c).W i = ⊥ := P.trunc_below c h

def endpoint : Edge ((side P).window c) (truncated P c) where
  f := (side P).neg.factor (Y:=truncated P c) c
    ((side P).incl.thenMap (P.cutArrow c)) (truncated_low P c)
  qi := by
    apply ((side P).neg.factor_quasi (Y:=truncated P c) c _ _).mpr
    intro i hi
    have e : ⇑(((side P).incl.thenMap (P.cutArrow c)).onH i) =
        ⇑((P.cutArrow c).onH i) ∘ ⇑((side P).incl.onH i) :=
      funext ((side P).incl.thenMap_H (P.cutArrow c) i)
    exact (congrArg Function.Bijective e).mpr
      ((P.cohomology_bijective c i hi).comp (incl_side P i))

variable {c}

theorem endpoint_natural {i : ℤ} (l : c ≤ i) (h : i ≤ 0) (x : H (side P) i) :
    (endpoint P c).equiv i ((side P).windowEquiv l h x) = (P.cutArrow c).onH i x := by
  rw [AlgebraDG.windowEquiv_eq]
  refine ((side P).neg.factor_H (Y:=truncated P c) c
    ((side P).incl.thenMap (P.cutArrow c)) (truncated_low P c) i _).trans ?_
  rw [StrictDG.thenMap_H]
  exact congrArg ((P.cutArrow c).onH i) (((side P).inclEquiv i h).apply_symm_apply x)

namespace Zigzag
variable (p : Zigzag (side P₁) (side P₂))

def cut (c : ℤ) : Zigzag (truncated P₁ c) (truncated P₂ c) :=
  (((nil _).bwd (endpoint P₁ c)).concat (p.window c)).fwd (endpoint P₂ c)

theorem cut_H {i : ℤ} (l : c ≤ i) (h : i ≤ 0) (x : H (side P₁) i) :
    (p.cut c).equiv i ((P₁.cutArrow c).onH i x) =
      (P₂.cutArrow c).onH i (p.equiv i x) := by
  rw [cut,equiv_fwd,concat_equiv,equiv_bwd,equiv_nil]
  simp only [LinearEquiv.trans_apply,LinearEquiv.refl_apply]
  rw [← endpoint_natural P₁ l h x,LinearEquiv.symm_apply_apply,window_natural,endpoint_natural]

end Zigzag

end HigherReconstruction.HHPrimitive.COS
