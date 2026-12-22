import HigherReconstruction.HHCellPair
import HigherReconstruction.HHBarDGCore

/-!
# Ordinary cohomology of Q in the actual minimal-letter coordinates

The suspended degree q corresponds to cohomological degree q+1.
The unary comparison is induced by the very same Taylor coefficients
used in (4.2). We check both injectivity and surjectivity on the quotient.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Layer
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone

universe u
variable {k R Q A B : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q) (t : Transition M N)
  (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (q : ℤ)

def lift : Top k M.g q →ₗ[k] HHSemi.cycles P (q+1) :=
  ((P.unaryQ t).comp (out k M.g q)).codRestrict _ (by
    intro x
    constructor
    · apply P.unaryQ_mem t
      intro a ha
      have h : M.g a = q := out_weight x ha
      omega
    · exact P.unaryQ_d t hm _)

def onH : Top k M.g q →ₗ[k] HHSemi.Cohom P (q+1) :=
  (HHSemi.cls P (q+1)).comp (lift P t hm q)

theorem onH_apply (x : Top k M.g q) :
    onH P t hm q x = HHSemi.cls P (q+1) (lift P t hm q x) := rfl

theorem lift_apply (x : Top k M.g q) :
    (lift P t hm q x).val = P.unaryQ t (out k M.g q x) := rfl

theorem lift_atom (a : A) (h : M.g a = q) :
    (lift P t hm q (basisQ k M.g q a h)).val = P.unsuspend (t.f [a]) := by
  change P.unsuspend (unary t.f (Finsupp.single a 1)) = _
  rw [unary_single]

include qi in
theorem onH_injective : Function.Injective (onH P t hm q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [onH_apply,HHSemi.cls_zero] at hx
  obtain ⟨z,_,ez⟩ := hx
  obtain ⟨y,rfl⟩ := P.unsuspend.surjective z
  apply Subtype.ext
  apply (unaryQuasi t hm qi).reflect x.val (-y)
  apply P.unsuspend.injective
  rw [map_neg,map_neg,← P.dQ_apply]
  exact ez.symm

include qi in
theorem onH_surjective : Function.Surjective (onH P t hm q) := by
  intro z
  obtain ⟨u,rfl⟩ := HHSemi.cls_surjective P (q+1) z
  let w := P.unsuspend.symm u.val
  have hw : P.unsuspend w = u.val := P.unsuspend.apply_symm_apply u.val
  have pure : Word.Pure N.g q w := by
    intro b hb
    have h := P.pure_desuspension (i:=q+1) (x:=u.val) u.property.1 b hb
    omega
  have dw : N.d₁ w = 0 := by
    apply P.unsuspend.injective
    have e := P.dQ_apply w
    rw [hw,LinearMap.mem_ker.mp u.property.2] at e
    rw [map_zero]
    exact neg_eq_zero.mp e.symm
  have e := (Word.quasi_iff_graded t.iGrade (unary_grade N)).mp (unaryQuasi t hm qi)
  obtain ⟨x,y,hx,hy,ex⟩ := e.lift q w pure dw
  let v : Top k M.g q := ⟨x,(Finsupp.mem_supported k x).mpr (fun _ h => hx _ h)⟩
  refine ⟨v,sub_eq_zero.mp ?_⟩
  rw [onH_apply,← map_sub,HHSemi.cls_zero]
  refine ⟨P.unsuspend y,?_,?_⟩
  · apply P.weight_vec
    intro a ha
    have h := hy a ha
    omega
  · change P.dQ (P.unsuspend y) = P.unsuspend (unary t.f x) - u.val
    rw [P.dQ_apply,← hw,← ex,map_add]
    abel

def equiv (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) :
    Top k M.g q ≃ₗ[k] HHSemi.Cohom P (q+1) :=
  LinearEquiv.ofBijective (onH P t hm q) ⟨onH_injective P t hm qi q,onH_surjective P t hm qi q⟩

end HigherReconstruction.HHPrimitive.Layer
