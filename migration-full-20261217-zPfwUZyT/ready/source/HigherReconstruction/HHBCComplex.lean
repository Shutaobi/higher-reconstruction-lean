import HigherReconstruction.HHBCQuasi
import HigherReconstruction.HHLinearNormal
/-!
## Precomposition on the *actual* normalized right-module Hom complexes

The differential is the internal Hom differential, not an unsigned
precomposition with the bar differential.  Only the comparison of
resolutions is chosen; no choice of a cohomology comparison is made.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

theorem concentrated_internal (P : DGSide N Q) (W : RightAct k A T) :
    DirectSum.IsInternal (concentrated P W).weight := by
  let wt := fun i : ℤ => if i = 0 then (⊤ : Submodule k T) else ⊥
  apply internal_of_weight_projection wt (fun i => if i=0 then LinearMap.id else 0)
  · apply top_unique
    exact le_iSup_of_le 0 (by simp [wt])
  · intro i x hx
    by_cases hi : i = 0
    · rw [if_pos hi]; rfl
    · have e : x = 0 := by simpa [wt,hi] using hx
      rw [e,map_zero]
  · intro i m ne x hx
    by_cases hi : i = 0
    · subst i
      have e : x = 0 := by simpa [wt,ne] using hx
      rw [e,map_zero]
    · rw [if_neg hi]; rfl

variable {j : Arrow D P} {q : R →ₐ[k] A} {U : RightAct k A S}
  (h : j.Over q)
  (l : Comparison j (normalResolution D (inflate q U)) (normalResolution P U))
  (W : RightAct k A T)

include h in
theorem pulled_hom (p : ℤ) (f : NormalTerm M S Λ →ₗ[k] T) :
    (normalTarget D (inflate q U)).GrMap (j.pull (concentrated P W)) p f ↔
      f ∈ normalCochains D (inflate q W) S p := by
  rw [← concentrated_hom]
  constructor
  · intro a
    refine ⟨?_,a.2⟩
    intro x t
    rw [← j.pull_inflated h W t (f x)]
    exact a.1 x t
  · intro a
    refine ⟨?_,a.2⟩
    intro x t
    rw [j.pull_inflated h W t (f x)]
    exact a.1 x t

include h in
theorem comp_mem (p : ℤ) (f : normalCochains P W S p) :
    f.val.comp l.map ∈ normalCochains D (inflate q W) S p := by
  apply (pulled_hom (U := U) h W p _).mp
  have g := (concentrated_hom P W p f.val).mpr f.property
  refine ⟨?_,fun i x hx => g.2 i _ (l.grade i x hx)⟩
  intro x a
  exact (congrArg f.val (l.right x a)).trans (g.1 _ (j.alg a))

def pre (h : j.Over q) (p : ℤ) :
    normalCochains P W S p →ₗ[k] normalCochains D (inflate q W) S p where
  toFun f := ⟨f.val.comp l.map,comp_mem h l W p f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def complex (h : j.Over q) :
    (linearNormal P U W).Hom (linearNormal D (inflate q U) (inflate q W)) where
  app := pre l W h
  comm p f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change (normalHomD P U W p f).val (l.map z) =
      (normalHomD D (inflate q U) (inflate q W) p (pre l W h p f)).val z
    rw [normalHomD_formula,normalHomD_formula,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    exact congrArg (fun a => _ • f.val a) (l.chain z)

#print axioms concentrated_internal
#print axioms pulled_hom
#print axioms complex
end HigherReconstruction.PeifferBar.NCCR.BCL
end
