import HigherReconstruction.PeifferLiteralNativeTaylorDefect

/-! Exact internal normalized Peiffer choice for the selected Taylor lift on the actual selected transfer. -/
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






section UnitCore
variable {J Q : Type u} [Ring Q] [Algebra k Q]

private theorem liftUnitCore (g : J → ℤ) (F : Words k J →ₗ[k] Q)
    (B : Letters k J →ₗ[k] Letters k J →ₗ[k] Q) (u : J) (hu : g u = -1)
    (shape : ∀ x y, B x y =
      -(F (letter (letterCut g (-1) x) * letter (letterCut g (-1) y))))
    (norm : ∀ a, F (word [u,a]) = 0 ∧ F (word [a,u]) = 0)
    (x : Letters k J) :
    B (Finsupp.single u 1) x = 0 ∧ B x (Finsupp.single u 1) = 0 := by
  classical
  have oneCut : letterCut g (-1) (Finsupp.single u (1:k)) = Finsupp.single u 1 := by
    apply letterCut_fixed
    intro j hj
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single j u (1:k)).mp hj
    exact le_of_eq hu.symm
  have cut (a : J) : letterCut g (-1) (Finsupp.single a (1:k)) =
      if -1 ≤ g a then Finsupp.single a 1 else 0 := by
    by_cases h : -1 ≤ g a
    · rw [if_pos h]
      apply letterCut_fixed
      intro j hj
      obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single j a (1:k)).mp hj
      exact h
    · rw [if_neg h]
      apply letterCut_killed
      intro j hj
      obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single j a (1:k)).mp hj
      exact lt_of_not_ge h
  have l : B (Finsupp.single u 1) = 0 := by
    apply HHBarMap.ext_letter
    intro a
    change B (Finsupp.single u 1) (Finsupp.single a 1) = 0
    rw [shape,oneCut,cut a]
    split
    · rw [letter_single,one_smul,letter_single,one_smul,← word_append]
      change -(F (word [u,a])) = 0
      rw [(norm a).1,neg_zero]
    · simp
  have r : B.flip (Finsupp.single u 1) = 0 := by
    apply HHBarMap.ext_letter
    intro a
    change B (Finsupp.single a 1) (Finsupp.single u 1) = 0
    rw [shape,oneCut,cut a]
    split
    · rw [letter_single,one_smul,letter_single,one_smul,← word_append]
      change -(F (word [a,u])) = 0
      rw [(norm a).2,neg_zero]
    · simp
  exact ⟨LinearMap.congr_fun l x,LinearMap.congr_fun r x⟩
end UnitCore

private theorem sectionUnitWord (i : A.Unmarked G) :
    HHPrimitive.Rebase.sectionZero i.transfer.M i.transfer.coords 1 =
      Finsupp.single i.transfer.M.u 1 := by
  letI := A.active
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  have h : Finsupp.single T.M.u (1:k) ∈ T.M.zeroLetters := by
    apply (T.M.mem_zeroLetters _).mpr
    intro a ha
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single a T.M.u (1:k)).mp ha
    exact T.M.unitGrade
  exact (congrArg E T.M.projUnit).symm.trans (HHPrimitive.Rebase.section_proj T.coords _ h)

/-- The lift from the original quotient vanishes in either unit slot. -/
theorem actual_balanced_lift_normalized (i : A.Unmarked G) (a : A₁) :
    letI := A.active
    actualBalancedTaylorLift i 1 a = 0 ∧ actualBalancedTaylorLift i a 1 = 0 := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F : Words k T.J →ₗ[k] W.Q := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let B : Letters k T.J →ₗ[k] Letters k T.J →ₗ[k] W.Q := actualCutTaylorLift i
  let vL : W.piece 1 := ⟨B (E 1) (E a),actualCutTaylorLift_mem i (E 1) (E a)⟩
  let vR : W.piece 1 := ⟨B (E a) (E 1),actualCutTaylorLift_mem i (E a) (E 1)⟩
  have e : E 1 = Finsupp.single T.M.u 1 := sectionUnitWord i
  have h := liftUnitCore T.M.g F B T.M.u T.M.unitGrade (fun _ _ => rfl)
    (actual_taylor_F₂_unit i) (E a)
  have hL : vL = 0 :=
    Subtype.ext ((congrArg (fun x => B x (E a)) e).trans h.1)
  have hR : vR = 0 :=
    Subtype.ext ((congrArg (fun x => B (E a) x) e).trans h.2)
  change W.balancedEquiv.symm (W.actual.π vL) = 0 ∧
    W.balancedEquiv.symm (W.actual.π vR) = 0
  constructor
  · rw [hL,map_zero,map_zero]
  · rw [hR,map_zero,map_zero]

/-- Read the literal degree-zero coordinate in the original ordinary algebra. -/
def actualTaylorSigma (i : A.Unmarked G) : A₁ →ₗ[k] Module.End R (R × M) := by
  letI := A.active
  let W := W₁
  exact W.out0.comp (actualUnaryTaylor i)

theorem actual_taylor_sigma_raw (i : A.Unmarked G) (a : A₁) :
    letI := A.active
    let W := W₁
    W.i (actualTaylorSigma i a) = actualUnaryTaylor i a := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let P := presentation W
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  have hx : E a ∈ T.M.zeroLetters := HHPrimitive.Rebase.section_mem T.coords a
  have ha : ∀ j ∈ (E a).support, T.M.g j = (0:ℤ) - 1 := by
    intro j hj
    exact (T.M.mem_zeroLetters _).mp hx j hj
  have hu : actualUnaryTaylor i a = P.unaryQ T.t (E a) :=
    COS.taylor_letter P T.t (E a)
  have hy : P.unaryQ T.t (E a) ∈ P.weight (0:ℤ) := P.unaryQ_mem T.t ha
  rw [(Adjoined.basis W).weight_eq (augmentation W) (0:ℤ)] at hy
  have hz : actualUnaryTaylor i a ∈ W.piece 0 := by
    rw [hu]
    exact hy
  let z : W.piece 0 := ⟨actualUnaryTaylor i a,hz⟩
  have h := W.degree0.apply_symm_apply z
  rw [W.degree0_inv] at h
  exact congrArg Subtype.val h

private theorem projectActualUnary (i : A.Unmarked G) (a : A₁) :
    letI := A.active
    aug W₁ (actualUnaryTaylor i a) = a := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let P := presentation W
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  have hu : actualUnaryTaylor i a = P.unaryQ T.t (E a) :=
    COS.taylor_letter P T.t (E a)
  calc
    aug W (actualUnaryTaylor i a) =
        P.π (P.unsuspend (unary T.t.f (E a))) := congrArg (aug W) hu
    _ = _ := (P.proj _).trans ((transition_proj T.t _).trans
      (HHPrimitive.Rebase.proj_section T.coords a))

private theorem actualSigmaUnit (i : A.Unmarked G) : actualTaylorSigma i 1 = 1 := by
  letI := A.active
  let W := W₁
  have back : Function.LeftInverse W.out0 W.i := W.out0_i
  apply back.injective
  change W.i (actualTaylorSigma i 1) = W.i 1
  exact (actual_taylor_sigma_raw i 1).trans ((actual_unary_taylor_one i).trans (map_one W.i).symm)

private theorem actualSigmaDefect (i : A.Unmarked G) (a b : A₁) :
    letI := A.active
    let W := W₁
    W.words.bd (actualBalancedTaylorLift i a b) =
      actualTaylorSigma i a * actualTaylorSigma i b - actualTaylorSigma i (a*b) := by
  letI := A.active
  let W := W₁
  have back : Function.LeftInverse W.out0 W.i := W.out0_i
  apply back.injective
  change W.i (W.words.bd (actualBalancedTaylorLift i a b)) =
    W.i (actualTaylorSigma i a * actualTaylorSigma i b - actualTaylorSigma i (a*b))
  have h := actual_balanced_taylor_defect i a b
  change W.i (W.words.bd (actualBalancedTaylorLift i a b)) =
    actualUnaryTaylor i a * actualUnaryTaylor i b - actualUnaryTaylor i (a*b) at h
  have hm : W.i (actualTaylorSigma i a * actualTaylorSigma i b) =
      actualUnaryTaylor i a * actualUnaryTaylor i b :=
    (map_mul W.i _ _).trans (congrArg₂ (fun x y : W.Q => x*y)
      (actual_taylor_sigma_raw i a) (actual_taylor_sigma_raw i b))
  have hs : W.i (actualTaylorSigma i a * actualTaylorSigma i b - actualTaylorSigma i (a*b)) =
      actualUnaryTaylor i a * actualUnaryTaylor i b - actualUnaryTaylor i (a*b) :=
    (map_sub W.i _ _).trans (congrArg₂ (fun x y : W.Q => x-y) hm
      (actual_taylor_sigma_raw i (a*b)))
  exact h.trans hs.symm

/-- An internal normalized Choice, with exactly the accepted literal
section and bilinear lift, not classical choice of some replacement. -/
def actualPeifferTaylorChoice (i : A.Unmarked G) : (balanced W₁).Choice := by
  letI := A.active
  let W := W₁
  refine { σ := actualTaylorSigma i
           v := actualBalancedTaylorLift i
           lift := ?_
           unital := actualSigmaUnit i
           defect := actualSigmaDefect i
           normL := fun a => (actual_balanced_lift_normalized i a).1
           normR := fun a => (actual_balanced_lift_normalized i a).2 }
  intro a
  exact (aug_coeff W (actualTaylorSigma i a)).symm.trans
    ((congrArg (aug W) (actual_taylor_sigma_raw i a)).trans (projectActualUnary i a))

#print axioms actual_balanced_lift_normalized
#print axioms actual_taylor_sigma_raw
#print axioms actualPeifferTaylorChoice
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
