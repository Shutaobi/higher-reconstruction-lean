import HigherReconstruction.PeifferLiteralNativeTaylorQuotient

/-! Exact bilinear Taylor lift in the original balanced quotient on the actual selected transfer. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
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

/-- Multiplication of the two exact cut letters in the original bar
word algebra, followed by the negative actual Taylor morphism. -/
def actualCutTaylorLift (i : A.Unmarked G) :
    letI := A.active
    Letters k i.transfer.J →ₗ[k] Letters k i.transfer.J →ₗ[k] (full W₁).T := by
  letI := A.active
  let T := i.transfer
  let j := (letter (k:=k) (A:=T.J)).comp (letterCut T.M.g (-1))
  let p := (presentation W₁).taylorQ T.t
  exact ((LinearMap.mul k (Words k T.J)).compl₁₂ j j).compr₂ (-p)

theorem actualCutTaylorLift_mem (i : A.Unmarked G) (x y : Letters k i.transfer.J) :
    letI := A.active
    let W := W₁
    actualCutTaylorLift i x y ∈ W.piece 1 := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let L := actualCutTaylorLift i
  have e : L.compr₂ (W.piece 1).mkQ = 0 := by
    apply HHBarMap.ext_letter
    intro a
    apply HHBarMap.ext_letter
    intro b
    let xₐ := Finsupp.single a (1:k)
    let yᵦ := Finsupp.single b (1:k)
    change (W.piece 1).mkQ (-(F (letter (letterCut T.M.g (-1) xₐ) *
      letter (letterCut T.M.g (-1) yᵦ)))) = 0
    rw [show letterCut T.M.g (-1) xₐ = _ from cutOne T.M.g a,
      show letterCut T.M.g (-1) yᵦ = _ from cutOne T.M.g b]
    by_cases ha : -1 ≤ T.M.g a
    · rw [if_pos ha]
      by_cases hb : -1 ≤ T.M.g b
      · rw [if_pos hb]
        have ga : T.M.g a = -1 := le_antisymm (T.M.nonpos a) ha
        have gb : T.M.g b = -1 := le_antisymm (T.M.nonpos b) hb
        obtain ⟨v,hv,_⟩ := actual_taylor_F₂_defect i a b ga gb
        rw [show letter (k:=k) xₐ = word [a] by simp [xₐ],
          show letter (k:=k) yᵦ = word [b] by simp [yᵦ], ← word_append]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hv ▸ v.property)
      · simp [if_neg hb]
    · simp [if_neg ha]
  have h : (W.piece 1).mkQ (L x y) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun e x) y
  exact (Submodule.Quotient.mk_eq_zero _).mp h

/-- The actual degree -1 lift, extended in both slots and passed through
exactly the original boundary quotient. Its arguments are the original H⁰. -/
def actualBalancedTaylorLift (i : A.Unmarked G) :
    letI := A.active
    let W := W₁
    W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.words.D := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let B := (actualCutTaylorLift i).compl₁₂ E E
  let Q : W.piece 1 →ₗ[k] W.words.D :=
    W.balancedEquiv.symm.toLinearMap.comp W.actual.π
  let B' : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.piece 1 :=
    LinearMap.mk₂ k (fun a b => ⟨B a b,actualCutTaylorLift_mem i (E a) (E b)⟩)
      (by intro a b c; exact Subtype.ext (show B (a+b) c = B a c + B b c by rw [map_add,LinearMap.add_apply]))
      (by intro t a b; exact Subtype.ext (show B (t • a) b = t • B a b by rw [map_smul,LinearMap.smul_apply]))
      (by intro a b c; exact Subtype.ext (map_add (B a) b c))
      (by intro t a b; exact Subtype.ext (map_smul (B a) t b))
  exact B'.compr₂ Q

#print axioms actualCutTaylorLift_mem
#print axioms actualBalancedTaylorLift
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
