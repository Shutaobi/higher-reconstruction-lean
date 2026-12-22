import HigherReconstruction.PeifferLiteralNativeTaylorChoiceLR

/-! Project the original signed Taylor relation to the exact Choice on the actual selected transfer. -/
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









section Coordinates
variable {J Γ : Type u} [Ring Γ] [Algebra k Γ]

private theorem sectionFix (D : HHBarMap.Model k J Γ)
    (h : Function.Bijective D.zeroCoordinates) (a : Γ) :
    letterCut D.g (-1) (HHPrimitive.Rebase.sectionZero D h a) =
      HHPrimitive.Rebase.sectionZero D h a := by
  let E := HHPrimitive.Rebase.sectionZero D h
  have hx : E a ∈ D.zeroLetters := HHPrimitive.Rebase.section_mem h a
  apply letterCut_fixed
  intro j hj
  exact le_of_eq (((D.mem_zeroLetters _).mp hx j hj).symm)

private theorem sectionSingle (D : HHBarMap.Model k J Γ)
    (h : Function.Bijective D.zeroCoordinates) (a : J) (ha : D.g a = -1) :
    HHPrimitive.Rebase.sectionZero D h (D.proj (Finsupp.single a 1)) =
      Finsupp.single a 1 := by
  apply HHPrimitive.Rebase.section_proj
  apply (D.mem_zeroLetters _).mpr
  intro j hj
  obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single j a (1:k)).mp hj
  exact ha
end Coordinates

private theorem choiceValue (i : A.Unmarked G) (a b : A₁) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let E := HHPrimitive.Rebase.sectionZero T.M T.coords
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    (actualPeifferTaylorChoice i).v a b =
      actualBalancedRead W (-(F (letter (E a) * letter (E b)))) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  refine (actual_choice_Taylor₂_read i a b).trans ?_
  apply congrArg (actualBalancedRead W)
  change -(F (letter (letterCut T.M.g (-1) (E a)) * letter (letterCut T.M.g (-1) (E b)))) =
    -(F (letter (E a) * letter (E b)))
  exact congrArg₂ (fun x y : Letters k T.J => -(F (letter x * letter y)))
    (sectionFix T.M T.coords a) (sectionFix T.M T.coords b)

/-- The two middle terms are the actual same Choice at original H⁰
products, using the same inverse coordinate and neither a fresh section
nor a re-interpretation of a vector as a bar basis index. -/
theorem actual_choice_Taylor_middle (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let E := HHPrimitive.Rebase.sectionZero T.M T.coords
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    t.v (x*y) z = actualBalancedRead W (-(F (letter (E (x*y)) * word [c]))) ∧
      t.v x (y*z) = actualBalancedRead W (-(F (word [a] * letter (E (y*z))))) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  have ea : letter (E x) = word [a] :=
    (congrArg letter (sectionSingle T.M T.coords a ha)).trans
      ((letter_single a (1:k)).trans (one_smul k (word [a])))
  have ec : letter (E z) = word [c] :=
    (congrArg letter (sectionSingle T.M T.coords c hc)).trans
      ((letter_single c (1:k)).trans (one_smul k (word [c])))
  exact ⟨(choiceValue i (x*y) z).trans
      (congrArg (fun q => actualBalancedRead W (-(F (letter (E (x*y)) * q)))) ec),
    (choiceValue i x (y*z)).trans
      (congrArg (fun q => actualBalancedRead W (-(F (q * letter (E (y*z)))))) ea)⟩

section LinearProjection
variable {Q D : Type u} [AddCommGroup Q] [AddCommGroup D] [Module k Q] [Module k D]

private theorem projectSigned (r : Q →ₗ[k] D) (m p q d x y : Q)
    (h : m - p + q = -d - x + y) (hd : r d = 0) :
    r m + r (-p) - r (-q) = r (-x) - r (-y) := by
  have h' := congrArg r h
  simp only [map_add,map_sub,map_neg,hd,neg_zero,zero_sub] at h'
  simpa only [map_neg,sub_eq_add_neg,neg_neg] using h'
end LinearProjection

/-- Apply the common native balanced read to the whole raw arity-three
relation. Its middle terms are already literal Choice values; the two
outer raw products are retained with signs, before the final gamma or
cyclic packaging. -/
theorem actual_choice_Taylor_projected (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    actualBalancedRead W (F (letter (T.M.m [a,b,c]))) + t.v (x*y) z - t.v x (y*z) =
      actualBalancedRead W (-(F (word [a]) * F (word [b,c]))) -
        actualBalancedRead W (-(F (word [a,b]) * F (word [c]))) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let P := presentation W
  let F : Words k T.J →ₗ[k] W.Q := P.taylorQ T.t
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let t := actualPeifferTaylorChoice i
  let r := actualBalancedRead W
  let m := F (letter (T.M.m [a,b,c]))
  let p := F (letter (E (x*y)) * word [c])
  let q := F (word [a] * letter (E (y*z)))
  let d : W.Q := P.dQ (F (word [a,b,c]))
  let u := F (word [a]) * F (word [b,c])
  let v := F (word [a,b]) * F (word [c])
  have eqd : P.dQ = W.d := (Adjoined.basis W).dQ_eq (augmentation W)
  have hd : r d = 0 :=
    (congrArg r (LinearMap.congr_fun eqd (F (word [a,b,c])))).trans
      (actual_choice_Taylor₃_read_boundary i a b c ha hb hc)
  have h : m - p + q = -d - u + v := actual_ternary_taylor i a b c ha hb hc
  have middle := actual_choice_Taylor_middle i a b c ha hc
  change t.v (x*y) z = r (-p) ∧ t.v x (y*z) = r (-q) at middle
  have hh := projectSigned r m p q d u v h hd
  exact (congrArg₂ (· - ·) (congrArg (fun w => r m + w) middle.1) middle.2).trans hh

#print axioms actual_choice_Taylor_middle
#print axioms actual_choice_Taylor_projected
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
