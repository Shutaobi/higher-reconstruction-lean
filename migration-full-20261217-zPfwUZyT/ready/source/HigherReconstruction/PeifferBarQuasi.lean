import HigherReconstruction.PeifferBarTransfer
import HigherReconstruction.HHBarDescent

/-! # Quasi-isomorphism on the literal unary homology groups -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

open TwoTerm
variable (P : Chart k A M) (Q : Chart k Λ D)
  {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M}
  (p : Coefficients X s a) (t : X.Choice)


theorem Coeff.eval_unary (O : Coeff k (A × M) (Λ × D)) (x : Letters k P.Idx) :
    Q.ev (unary (Coeff.raw P Q O) x) = O.a (P.ev x) := by
  have e : Q.ev.toLinearMap.comp (unary (Coeff.raw P Q O)) = O.a.comp P.ev.toLinearMap := by
    apply ext_letter
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,unary_single,Coeff.raw,
      LinearEquiv.apply_symm_apply,Coeff.evElt]
  exact LinearMap.congr_fun e x

theorem target_d (x : Letters k Q.Idx) :
    Q.ev ((target X Q).d₁ x) = -TwoTerm.d X (Q.ev x) := Coeff.eval_unary Q Q (dg X) x

theorem source_d (m : a.cycles) : (source P a m).d₁ = 0 := by
  apply ext_letter
  intro i
  rw [Model.d₁,unary_single,isMinimal,LinearMap.zero_apply]

theorem comparison_unary (x : Letters k P.Idx) :
    Q.ev (unary (comparison P Q p t).f x) = F₁ p t (P.ev x) :=
  Coeff.eval_unary P Q (morph p t) x

theorem comparison_quasi :
    Function.Bijective (Unary.onH ((source P a (minimal p t)).d₁_unary (target X Q)
      (comparison P Q p t).amap)) := by
  apply (Unary.bijective_iff _).mpr
  constructor
  · intro x _ y h
    refine ⟨0,?_⟩
    rw [map_zero]
    apply P.ev.injective
    rw [map_zero]
    have h₁ := congrArg Q.ev h
    rw [comparison_unary,target_d] at h₁
    have uniq := unique_cohomology p t (0 : Λ × D) (map_zero _)
    apply uniq.unique
    · exact ⟨Q.ev y, by rw [h₁,neg_add_cancel]⟩
    · exact ⟨0, by rw [map_zero,map_zero,zero_add]⟩
  · intro y hy
    have h : TwoTerm.d X (Q.ev y) = 0 := by
      have e := congrArg Q.ev hy
      rw [target_d,map_zero,neg_eq_zero] at e
      exact e
    obtain ⟨x,⟨z,hz⟩,_⟩ := unique_cohomology p t (Q.ev y) h
    refine ⟨P.ev.symm x,by rw [source_d,LinearMap.zero_apply],Q.ev.symm (-z),?_⟩
    apply Q.ev.injective
    rw [map_add,comparison_unary,target_d,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,map_neg,neg_neg,hz]

theorem signed_kappa (u : X.Choice) :
    a.kappa (minimal p t) = -a.kappa (p.cycle u) :=
  (TwoTerm.canonical p t).all_choices u

theorem same_cyclic (u : X.Choice) :
    FixedPhi.cyclic C (a.kappa (p.cycle u)) = FixedPhi.cyclic C (a.kappa (minimal p t)) :=
  p.cyclic_transfer (TwoTerm.canonical p t).toTransfer u

#print axioms comparison_quasi
#print axioms signed_kappa
#print axioms same_cyclic
end HigherReconstruction.PeifferBar

