import HigherReconstruction.PeifferLiteralNativeTaylorProjected

/-! Identify the two pure outer slots and the actual raw suspended gamma on the actual selected transfer. -/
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










section Pure
variable {J Γ : Type u} [Ring Γ] [Algebra k Γ]

private theorem pureSectionWord (D : HHBarMap.Model k J Γ)
    (h : Function.Bijective D.zeroCoordinates) (a : J) (ha : D.g a = -1) :
    HHPrimitive.Rebase.sectionZero D h (D.proj (Finsupp.single a 1)) =
      Finsupp.single a 1 := by
  apply HHPrimitive.Rebase.section_proj
  apply (D.mem_zeroLetters _).mpr
  intro j hj
  obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single j a (1:k)).mp hj
  exact ha

private theorem pureCutWord (D : HHBarMap.Model k J Γ)
    (h : Function.Bijective D.zeroCoordinates) (a : J) (ha : D.g a = -1) :
    letter (letterCut D.g (-1)
      (HHPrimitive.Rebase.sectionZero D h (D.proj (Finsupp.single a 1)))) = word [a] := by
  rw [pureSectionWord D h a ha]
  have cut : letterCut D.g (-1) (Finsupp.single a (1:k)) = Finsupp.single a 1 := by
    apply letterCut_fixed
    intro j hj
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single j a (1:k)).mp hj
    exact le_of_eq ha.symm
  rw [cut,letter_single,one_smul]
end Pure

private theorem unaryPure (i : A.Unmarked G) (a : i.transfer.J) (ha : i.transfer.M.g a = -1) :
    letI := A.active
    let W := W₁
    let F : Words k i.transfer.J →ₗ[k] W.Q := (presentation W).taylorQ i.transfer.t
    actualUnaryTaylor i (i.transfer.M.proj (Finsupp.single a 1)) = F (word [a]) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  change F (letter (E (T.M.proj (Finsupp.single a 1)))) = F (word [a])
  exact congrArg F ((congrArg letter (pureSectionWord T.M T.coords a ha)).trans
    ((letter_single a (1:k)).trans (one_smul k (word [a]))))

private theorem binaryPure (i : A.Unmarked G) (a b : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    let E := HHPrimitive.Rebase.sectionZero T.M T.coords
    actualCutTaylorLift i (E (T.M.proj (Finsupp.single a 1)))
      (E (T.M.proj (Finsupp.single b 1))) = -(F (word [a,b])) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  change -(F (letter (letterCut T.M.g (-1) (E (T.M.proj (Finsupp.single a 1)))) *
    letter (letterCut T.M.g (-1) (E (T.M.proj (Finsupp.single b 1)))))) = -(F (word [a,b]))
  have h : word (k:=k) [a] * word [b] = word [a,b] := (word_append [a] [b]).symm
  exact (congrArg₂ (fun x y : Words k T.J => -(F (x*y)))
    (pureCutWord T.M T.coords a ha) (pureCutWord T.M T.coords b hb)).trans
    (congrArg (fun w => -(F w)) h)

/-- Both outer raw Taylor terms are the exact mixed actions of the
same Choice, at the actual projections of these pure basis slots. -/
theorem actual_choice_Taylor_outer (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    actualBalancedRead W (-(F (word [a]) * F (word [b,c]))) =
        (balanced W).act.L (t.σ x) (t.v y z) ∧
    actualBalancedRead W (-(F (word [a,b]) * F (word [c]))) =
        (balanced W).act.R (t.σ z) (t.v x y) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let r := actualBalancedRead W
  have mixed := actual_choice_Taylor_mixed_read i x y z
  have hL : -(F (word [a]) * F (word [b,c])) =
      F (word [a]) * -(F (word [b,c])) :=
    (mul_neg (F (word [a])) (F (word [b,c]))).symm
  have hR : -(F (word [a,b]) * F (word [c])) =
      -(F (word [a,b])) * F (word [c]) := (neg_mul _ _).symm
  constructor
  · exact (congrArg r hL).trans
      ((congrArg₂ (fun p q : W.Q => r (p*q)) (unaryPure i a ha).symm
        (binaryPure i b c hb hc).symm).trans mixed.1)
  · exact (congrArg r hR).trans
      ((congrArg₂ (fun p q : W.Q => r (p*q)) (binaryPure i a b ha hb).symm
        (unaryPure i c hc).symm).trans mixed.2)

private theorem moveGammaTerms {D : Type u} [AddCommGroup D] (m p q l r : D)
    (h : m + p - q = l - r) : m = l - p + q - r := by
  calc
    m = (m + p - q) - p + q := by abel
    _ = (l - r) - p + q := congrArg (fun d => d - p + q) h
    _ = l - p + q - r := by abel

/-- The raw suspended selected m₃ reads as the exact gamma on the
original balanced module, on actual degree zero basis inputs.
This is not a sign assertion about a differently unsuspended model. -/
theorem actual_native_raw_m₃_gamma (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    actualBalancedRead W (F (letter (T.M.m [a,b,c]))) =
      gamma (balanced W).act t.σ (fun p q => t.v p q) x y z := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let t := actualPeifferTaylorChoice i
  let m := actualBalancedRead W (F (letter (T.M.m [a,b,c])))
  let p := t.v (x*y) z
  let q := t.v x (y*z)
  let l := (balanced W).act.L (t.σ x) (t.v y z)
  let r := (balanced W).act.R (t.σ z) (t.v x y)
  have outer := actual_choice_Taylor_outer i a b c ha hb hc
  have projected := actual_choice_Taylor_projected i a b c ha hb hc
  have h : m + p - q = l - r :=
    projected.trans (congrArg₂ (· - ·) outer.1 outer.2)
  exact moveGammaTerms m p q l r h

#print axioms actual_choice_Taylor_outer
#print axioms actual_native_raw_m₃_gamma
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
