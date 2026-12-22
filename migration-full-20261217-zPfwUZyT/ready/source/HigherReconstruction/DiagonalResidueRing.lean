import HigherReconstruction.DiagonalResidueIdeal

/-!
# S/I, with every Laurent exponent retained

The ideal obtained by extending (z,y) to S is precisely its scalar
multiple of the full S-module. The quotient inherits an honest grading.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal DiagonalWeights
open DiagonalCurved DiagonalPowerBoxes

variable {k I : Type*} [Field k] [Fintype I]

abbrev ideal (k I : Type*) [Field k] [Fintype I] : Ideal (S k I) :=
  Ideal.map put (maximal k I)
abbrev Bar (k I : Type*) [Field k] [Fintype I] := S k I ⧸ ideal k I
abbrev modI (k I : Type*) [Field k] [Fintype I] : S k I →ₗ[S k I] Bar k I :=
  (ideal k I).mkQ

theorem extend (x : S k I) :
    x ∈ ideal k I ↔ x ∈ cut (Periodic k) (S k I) (Finset.univ : Finset (I ⊕ I)) 0 := by
  let c := cut (Periodic k) (S k I) (Finset.univ : Finset (I ⊕ I)) 0
  let J : Ideal (S k I) := {
    carrier := c
    zero_mem' := c.zero_mem
    add_mem' := c.add_mem
    smul_mem' := fun s _ h => cut_map (LinearMap.mulLeft (Coeff k I) s) _ _ h }
  constructor
  · have h : ideal k I ≤ J := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      have hi : a • (1 : S k I) ∈ c := Submodule.smul_mem_smul ha Submodule.mem_top
      rw [Algebra.smul_def,mul_one] at hi
      exact hi
    exact fun hx => h hx
  · intro hx
    refine Submodule.smul_induction_on (p := fun x => x ∈ ideal k I) hx ?_ ?_
    · intro a ha y _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem put ha)
    · exact fun _ _ => Submodule.add_mem _

theorem modI_zero (x : S k I) :
    modI k I x = 0 ↔ x ∈ cut (Periodic k) (S k I) (Finset.univ : Finset (I ⊕ I)) 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans (extend x)

theorem coeff_zero {x : S k I} (hx : modI k I x = 0) (q : ℤ) :
    x q ∈ maximal k I := by
  refine Submodule.smul_induction_on (p := fun y : S k I => y q ∈ maximal k I)
    ((modI_zero x).mp hx) ?_ ?_
  · intro a ha y _
    exact Ideal.mul_mem_right _ _ ha
  · exact fun _ _ => Submodule.add_mem _

def barPart (k I : Type*) [Field k] [Fintype I] (n : ℤ) : Submodule (Coeff k I) (Bar k I) where
  carrier := {x | ∃ s, Mono n s ∧ modI k I s = x}
  zero_mem' := ⟨0,Mono.zero _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,hx.add hy,map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    refine ⟨a • x,?_,?_⟩
    · rw [Algebra.smul_def]
      simpa only [zero_add] using (Mono.base a).mul hx
    · rw [← IsScalarTower.algebraMap_smul (S k I) a,map_smul,IsScalarTower.algebraMap_smul]

variable (F : MvPowerSeries I (Periodic k))

def residue (h : constantCoeff F = 0) (a : ℤ) : Object (Coeff k I) (S k I) (Bar k I)
    (period * put (difference F)) where
  part n := barPart k I (n+a)
  D := 0
  homogeneous := fun _ _ _ => Submodule.zero_mem _
  square x := by
    obtain ⟨s,rfl⟩ := (ideal k I).mkQ_surjective x
    rw [← map_smul,smul_eq_mul]
    exact ((Submodule.Quotient.mk_eq_zero _).mpr
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem put (difference_mem F h))))).symm

#print axioms extend
#print axioms coeff_zero
#print axioms residue
end
end HigherReconstruction.DiagonalResidue
