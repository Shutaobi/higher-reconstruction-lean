import HigherReconstruction.PeifferLiteralNativeTaylorQuotient

/-! Exact bilinear Taylor lift in the original balanced quotient on the actual selected transfer. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k




private theorem cutOne {J : Type u} (g : J → ℤ) (a : J) :
    letterCut g (-1) (Finsupp.single a (1:k)) =
      if -1 ≤ g a then Finsupp.single a 1 else 0 := by
  classical
  by_cases h : -1 ≤ g a
  · rw [if_pos h]
    apply letterCut_fixed
    intro b hb
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    exact h
  · rw [if_neg h]
    apply letterCut_killed
    intro b hb
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    exact lt_of_not_ge h


section Ranges
variable {J Q : Type u} [AddCommGroup Q] [Module k Q]

private def cutLift (g : J → ℤ) (F : Words k J →ₗ[k] Q) :
    Letters k J →ₗ[k] Letters k J →ₗ[k] Q :=
  let j := (letter (k:=k) (A:=J)).comp (letterCut g (-1))
  ((LinearMap.mul k (Words k J)).compl₁₂ j j).compr₂ (-F)

private theorem cutLift_mem (g : J → ℤ) (F : Words k J →ₗ[k] Q)
    (S : Submodule k Q)
    (good : ∀ a b, -1 ≤ g a → -1 ≤ g b → -(F (word [a,b])) ∈ S)
    (u v : Letters k J) : cutLift g F u v ∈ S := by
  classical
  have e : (cutLift g F).compr₂ S.mkQ = 0 := by
    apply HHBarMap.ext_letter
    intro a
    apply HHBarMap.ext_letter
    intro b
    change S.mkQ (-(F (letter (letterCut g (-1) (Finsupp.single a 1)) *
      letter (letterCut g (-1) (Finsupp.single b 1))))) = 0
    by_cases ha : -1 ≤ g a
    · rw [cutOne g a,if_pos ha]
      by_cases hb : -1 ≤ g b
      · rw [cutOne g b,if_pos hb,letter_single,one_smul,letter_single,one_smul,← word_append]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (good a b ha hb)
      · rw [cutOne g b,if_neg hb]
        simp
    · rw [cutOne g a,if_neg ha]
      simp
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (LinearMap.congr_fun (LinearMap.congr_fun e u) v)
end Ranges

/-- Multiplication of the two exact cut letters in the original word algebra. -/
def actualCutTaylorLift (i : A.Unmarked G) :
    letI := A.active
    Letters k i.transfer.J →ₗ[k] Letters k i.transfer.J →ₗ[k] (full W₁).T :=
  letI := A.active
  cutLift i.transfer.M.g ((presentation W₁).taylorQ i.transfer.t)

theorem actualCutTaylorLift_mem (i : A.Unmarked G) (x y : Letters k i.transfer.J) :
    letI := A.active
    let W := W₁
    actualCutTaylorLift i x y ∈ W.piece 1 := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  have h : ∀ a b : T.J, -1 ≤ T.M.g a → -1 ≤ T.M.g b → -(F (word [a,b])) ∈ W.piece 1 := by
    intro a b ha hb
    have ga : T.M.g a = -1 := le_antisymm (T.M.nonpos a) ha
    have gb : T.M.g b = -1 := le_antisymm (T.M.nonpos b) hb
    obtain ⟨v,hv,_⟩ := actual_taylor_F₂_defect i a b ga gb
    exact hv ▸ v.property
  exact cutLift_mem T.M.g F (W.piece 1) h x y

section Package
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]

private abbrev BalancedTaylorMap (W : HAdjoin.Data k Λ) :=
  W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.words.D

private def balanceRaw (W : HAdjoin.Data k Λ)
    (B : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.Q)
    (mem : ∀ a b, B a b ∈ W.piece 1) : BalancedTaylorMap W := by
  let Q : W.piece 1 →ₗ[k] W.words.D :=
    W.balancedEquiv.symm.toLinearMap.comp W.actual.π
  let b (a c : W.words.fragment.H0) : W.piece 1 := ⟨B a c,mem a c⟩
  let B' : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.piece 1 :=
    LinearMap.mk₂ k b
      (by intro a c d; exact Subtype.ext (show B (a+c) d = B a d + B c d by rw [map_add,LinearMap.add_apply]))
      (by intro t a c; exact Subtype.ext (show B (t • a) c = t • B a c by rw [map_smul,LinearMap.smul_apply]))
      (by intro a c d; exact Subtype.ext (map_add (B a) c d))
      (by intro t a c; exact Subtype.ext (map_smul (B a) t c))
  exact B'.compr₂ Q
end Package

/-- The same lift in both slots, through actual π and balancedEquiv
and with coordinates on precisely the original H⁰. -/
def actualBalancedTaylorLift (i : A.Unmarked G) :
    letI := A.active
    BalancedTaylorMap W₁ := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let B := (actualCutTaylorLift i).compl₁₂ E E
  exact balanceRaw W B (fun a b => actualCutTaylorLift_mem i (E a) (E b))

#print axioms actualCutTaylorLift_mem
#print axioms actualBalancedTaylorLift
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
