import HigherReconstruction.HHBCRealization
/-!
## The arrow for the signed idempotent quotient, with the actual right action

Every displayed operation is on the original quotient with generator
of degree −1.  The resulting equivalence acts by restriction and the
displayed comparison map, for every integer and any two right H⁰-modules.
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

open Adjoined

section actions
variable (q : Λ →ₐ[k] A) [Module Aᵐᵒᵖ S] [IsScalarTower k Aᵐᵒᵖ S]

theorem inflate_eq :
    letI := res q S
    letI := tower q S
    inflate q (rightAct k A S) = rightAct k Λ S := by
  rfl

end actions

variable [Nontrivial Λ] (X : HAdjoin.Data k Λ) [Nontrivial X.words.fragment.H0]

def adjoin : Arrow (algebra k Λ) (presentation X) where
  alg := X.i
  grade := by
    intro i x hx
    rw [COS.HomBasis.weight_eq] at hx ⊢
    change x ∈ weight k Λ i at hx
    change X.i x ∈ X.signedPiece i
    by_cases hi : i=0
    · subst i
      rw [X.signed_nonpos le_rfl]
      exact X.i_mem x
    · rw [weight,if_neg hi,Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
  chain x := by
    rw [COS.HomBasis.dQ_eq,COS.HomBasis.dQ_eq]
    change X.i 0 = X.d (X.i x)
    rw [map_zero,X.d_i]

theorem over : (adjoin X).Over X.words.fragment.q := aug_coeff X

theorem coefficient_action
    (V : RightAct k X.words.fragment.H0 S) (a : Λ) (s : S) :
    ((adjoin X).pull (concentrated (presentation X) V)).action.act a s =
      V.act (X.words.fragment.q a) s := (adjoin X).pull_inflated (over X) V a s

omit [Nontrivial Λ] in
theorem presentation_checks :
    X.e * X.e = X.e ∧ X.i X.e * X.hc = X.hc ∧
    X.hc * X.i X.e = X.hc ∧
    X.hc ∈ (presentation X).weight (-1) ∧
    (presentation X).dQ X.hc = X.i X.e ∧
    (presentation X).π X.hc = 0 ∧
    (presentation X).π (X.i (1-X.e)) = 1 := by
  refine ⟨X.words.he,X.eh,X.he,?_,?_,aug_h X,?_⟩
  · rw [COS.HomBasis.weight_eq]
    change X.hc ∈ X.signedPiece (-1)
    rw [X.signed_nonpos (by decide)]
    exact X.h_mem
  · rw [COS.HomBasis.dQ_eq]
    exact X.d_h
  · change aug X (X.i (1-X.e)) = 1
    rw [aug_coeff,map_sub,map_one,aug_e,sub_zero]

/-- Every arrow on the chosen normalized complexes is actual restriction
followed by a map of resolutions; the two module structures are not
selected anew by an abstract identification. -/
def actual_ext (bcl : FullyFaithful (adjoin X))
    (S T : Type u) [AddCommGroup S] [Module k S] [Module X.words.fragment.H0ᵐᵒᵖ S]
    [IsScalarTower k X.words.fragment.H0ᵐᵒᵖ S] [AddCommGroup T] [Module k T]
    [Module X.words.fragment.H0ᵐᵒᵖ T] [IsScalarTower k X.words.fragment.H0ᵐᵒᵖ T]
    (i : ℤ) :
    letI := res X.words.fragment.q S
    letI := res X.words.fragment.q T
    letI := tower X.words.fragment.q S
    letI := tower X.words.fragment.q T
    Intrinsic.Ext (presentation X) S T i ≃ₗ[k] Ext k Λ S T i := by
  let U := rightAct k X.words.fragment.H0 S
  let V := rightAct k X.words.fragment.H0 T
  let l := comparison (adjoin X)
    (normalResolution (algebra k Λ) (inflate X.words.fragment.q U))
    (normalResolution (presentation X) U) (over X)
  exact extAlong (over X) l V bcl i

theorem actual_restriction (bcl : FullyFaithful (adjoin X)) :
    Restriction (presentation X) X.words.fragment.q := by
  intro S T _ _ _ _ _ _ _ _ _ _ i
  exact ⟨actual_ext X bcl S T i⟩

#print axioms inflate_eq
#print axioms adjoin
#print axioms presentation_checks
#print axioms coefficient_action
#print axioms actual_ext
#print axioms actual_restriction
end HigherReconstruction.PeifferBar.NCCR.BCL
end
