import HigherReconstruction.PeifferLiteralNativeTaylorBilinear

/-! Exact all-input boundary of the selected Taylor lift on the actual selected transfer. -/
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
local notation "A₁" => Corner.A (C R M) k





section Raw
variable {J Γ Q : Type u} [Ring Γ] [Algebra k Γ] [Ring Q] [Algebra k Q]

private theorem cutAtom (g : J → ℤ) (a : J) :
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

private theorem extendExactDefect
    (g : J → ℤ) (F : Words k J →ₗ[k] Q) (d : Q →ₗ[k] Q)
    (p : Letters k J →ₗ[k] Γ) (s : Γ →ₗ[k] Q)
    (B : Letters k J →ₗ[k] Letters k J →ₗ[k] Q)
    (shape : ∀ a b, B a b =
      -(F (letter (letterCut g (-1) a) * letter (letterCut g (-1) b))))
    (basis : ∀ a b, -1 ≤ g a → -1 ≤ g b →
      d (-(F (word [a,b]))) = F (word [a]) * F (word [b]) -
        s (p (Finsupp.single a 1) * p (Finsupp.single b 1)))
    (x y : Letters k J) :
    let x' := letterCut g (-1) x
    let y' := letterCut g (-1) y
    d (B x y) = F (letter x') * F (letter y') - s (p x' * p y') := by
  let K := letterCut (k:=k) g (-1)
  let u := F.comp (letter.comp K)
  let q := p.comp K
  let L := B.compr₂ d
  let R := (LinearMap.mul k Q).compl₁₂ u u -
      ((LinearMap.mul k Γ).compl₁₂ q q).compr₂ s
  have e : L = R := by
    apply HHBarMap.ext_letter
    intro a
    apply HHBarMap.ext_letter
    intro b
    let A₀ := Finsupp.single a (1:k)
    let B₀ := Finsupp.single b (1:k)
    change d (B A₀ B₀) = F (letter (K A₀)) * F (letter (K B₀)) -
      s (p (K A₀) * p (K B₀))
    rw [shape]
    change d (-(F (letter (K A₀) * letter (K B₀)))) =
      F (letter (K A₀)) * F (letter (K B₀)) - s (p (K A₀) * p (K B₀))
    by_cases ha : -1 ≤ g a
    · have ea : K A₀ = A₀ := (cutAtom g a).trans (if_pos ha)
      rw [ea]
      by_cases hb : -1 ≤ g b
      · have eb : K B₀ = B₀ := (cutAtom g b).trans (if_pos hb)
        rw [eb]
        rw [show letter (k:=k) A₀ = word [a] by simp [A₀],
          show letter (k:=k) B₀ = word [b] by simp [B₀], ← word_append]
        exact basis a b ha hb
      · have eb : K B₀ = 0 := (cutAtom g b).trans (if_neg hb)
        rw [eb]
        simp
    · have ea : K A₀ = 0 := (cutAtom g a).trans (if_neg ha)
      rw [ea]
      simp
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y
end Raw

/-- The full Taylor unary section, on exactly the original H⁰. -/
def actualUnaryTaylor (i : A.Unmarked G) :
    letI := A.active
    let W := W₁
    A₁ →ₗ[k] W.Q :=
  letI := A.active
  let T := i.transfer
  ((presentation W₁).taylorQ T.t).comp
    (letter.comp (HHPrimitive.Rebase.sectionZero T.M T.coords))

/-- Exact differential of cut −F₂ on arbitrary original H⁰ inputs.
Both sides are evaluations in the actual raw Q; no alternative lift is used. -/
theorem actual_full_taylor_defect (i : A.Unmarked G) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let E := HHPrimitive.Rebase.sectionZero T.M T.coords
    let s := actualUnaryTaylor i
    ∀ a b : A₁,
      W.d (actualCutTaylorLift i (E a) (E b)) = s a * s b - s (a*b) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let P := presentation W
  let F : Words k T.J →ₗ[k] W.Q := P.taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let s : A₁ →ₗ[k] W.Q := actualUnaryTaylor i
  let B : Letters k T.J →ₗ[k] Letters k T.J →ₗ[k] W.Q := actualCutTaylorLift i
  change ∀ a b : A₁, W.d (B (E a) (E b)) = s a * s b - s (a*b)
  intro a b
  have basis (x y : T.J) (hx : -1 ≤ T.M.g x) (hy : -1 ≤ T.M.g y) :
      W.d (-(F (word [x,y]))) = F (word [x]) * F (word [y]) -
        s (T.M.proj (Finsupp.single x 1) * T.M.proj (Finsupp.single y 1)) := by
    have eqd : P.dQ = W.d := (Adjoined.basis W).dQ_eq (augmentation W)
    exact (LinearMap.congr_fun eqd (-(F (word [x,y])))).symm.trans
      (actual_binary_taylor i x y (le_antisymm (T.M.nonpos x) hx) (le_antisymm (T.M.nonpos y) hy))
  have fix (c : A₁) : letterCut T.M.g (-1) (E c) = E c := by
    apply letterCut_fixed
    intro j hj
    have hmem : E c ∈ T.M.zeroLetters := HHPrimitive.Rebase.section_mem T.coords c
    exact le_of_eq (((T.M.mem_zeroLetters _).mp hmem j hj).symm)
  have h := extendExactDefect T.M.g F W.d T.M.proj s B (fun _ _ => rfl) basis (E a) (E b)
  change W.d (B (E a) (E b)) =
    F (letter (letterCut T.M.g (-1) (E a))) * F (letter (letterCut T.M.g (-1) (E b))) -
      s (T.M.proj (letterCut T.M.g (-1) (E a)) * T.M.proj (letterCut T.M.g (-1) (E b))) at h
  rw [fix a,fix b,HHPrimitive.Rebase.proj_section,HHPrimitive.Rebase.proj_section] at h
  exact h

/-- The unary section takes 1 to 1 in the exact raw target. -/
theorem actual_unary_taylor_one (i : A.Unmarked G) :
    letI := A.active
    actualUnaryTaylor i 1 = 1 := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  have h : Finsupp.single T.M.u (1:k) ∈ T.M.zeroLetters := by
    apply (T.M.mem_zeroLetters _).mpr
    intro a ha
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single a T.M.u (1:k)).mp ha
    exact T.M.unitGrade
  have hu : E 1 = Finsupp.single T.M.u 1 :=
    (congrArg E T.M.projUnit).symm.trans (HHPrimitive.Rebase.section_proj T.coords _ h)
  change F (letter (E 1)) = 1
  rw [hu,letter_single,one_smul]
  exact (COS.taylor (presentation W) T.t).unit

/-- Exact all-input boundary on the already constructed balanced map. -/
theorem actual_balanced_taylor_defect (i : A.Unmarked G) :
    letI := A.active
    let W := W₁
    let s := actualUnaryTaylor i
    ∀ a b : A₁,
      (W.evenIso (W.words.bd (actualBalancedTaylorLift i a b))).val =
        s a * s b - s (a*b) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let s : A₁ →ₗ[k] W.Q := actualUnaryTaylor i
  change ∀ a b : A₁, (W.evenIso (W.words.bd (actualBalancedTaylorLift i a b))).val =
    s a * s b - s (a*b)
  intro a b
  let v : W.piece 1 :=
    ⟨actualCutTaylorLift i (E a) (E b),actualCutTaylorLift_mem i (E a) (E b)⟩
  have hv : actualBalancedTaylorLift i a b = W.balancedEquiv.symm (W.actual.π v) := rfl
  have hb : W.evenIso (W.words.bd (actualBalancedTaylorLift i a b)) = W.actualD₁ v :=
    (congrArg (fun z => W.evenIso (W.words.bd z)) hv).trans
      ((W.balancedEquiv_bd _).symm.trans
        ((congrArg W.actual.bd (W.balancedEquiv.apply_symm_apply _)).trans (W.actual.bd_π v)))
  exact (congrArg Subtype.val hb).trans (actual_full_taylor_defect i a b)

#print axioms actual_balanced_taylor_defect
#print axioms actual_full_taylor_defect
#print axioms actual_unary_taylor_one
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
