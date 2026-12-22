import HigherReconstruction.CorrectedCycleLifts
import HigherReconstruction.EndDiagonalTwoSymbols

/-!
# A finite product computation on literal corrected-only lifts

Project the actual End composition of two degree-one c-only lifts.
The result is their exterior product plus the exact specialized
Clifford scalar. This is not global multiplicativity.
-/

namespace HigherReconstruction.CorrectedLiftProduct

open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts EndDiagonalTwoSymbols
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights

noncomputable section

section Generic

variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]

theorem map_two_symbols (f : R →+* T) (g : V →ₛₗ[f] W) (x y : V) (r : R) :
    SemilinearExterior.map f g (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y +
      algebraMap R (Ext R V) r) =
      ExteriorAlgebra.ι T (g x) * ExteriorAlgebra.ι T (g y) + algebraMap T (Ext T W) (f r) := by
  rw [map_add, map_mul, SemilinearExterior.map_ι, SemilinearExterior.map_ι,
    SemilinearExterior.map_coefficient]

end Generic

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def correctionScalar (F : P k I) (x y : TargetVectors k I) : Target k I :=
  specialize (mixedBilin period (corr (embedPotential F)) (cVectorLift x) (cVectorLift y))

omit [CharZero k] in
theorem liftEnd_ι (F : P k I) (x : TargetVectors k I) :
    liftEnd F (ExteriorAlgebra.ι (Target k I) x) =
      generator period (corr (embedPotential F)) (cVectorLift x) := by
  apply (diagonalSymbol F).injective
  change (diagonalSymbol F) ((diagonalSymbol F).symm
      (cLiftExterior (ExteriorAlgebra.ι (Target k I) x))) =
    endSymbol period (corr (embedPotential F))
      (generator period (corr (embedPotential F)) (cVectorLift x))
  rw [LinearEquiv.apply_symm_apply, endSymbol_generator]
  exact SemilinearExterior.map_ι _ _ _

omit [CharZero k] in
/-- Product on the actual lifted generators, reduced by the literal
exterior projection. The correction is not silently discarded. -/
theorem projectEnd_two_lifts (F : P k I) (x y : TargetVectors k I) :
    projectEnd F (liftEnd F (ExteriorAlgebra.ι (Target k I) x) *
        liftEnd F (ExteriorAlgebra.ι (Target k I) y)) =
      ExteriorAlgebra.ι (Target k I) x * ExteriorAlgebra.ι (Target k I) y +
        algebraMap (Target k I) (Ext (Target k I) (TargetVectors k I)) (correctionScalar F x y) := by
  rw [liftEnd_ι, liftEnd_ι]
  change cProjectExterior (endSymbol period (corr (embedPotential F))
    (generator period (corr (embedPotential F)) (cVectorLift x) *
      generator period (corr (embedPotential F)) (cVectorLift y))) = _
  rw [endSymbol_two_generators]
  have h := map_two_symbols (specialize (k := k) (I := I)) (cVectorProject (k := k) (I := I))
    (cVectorLift x) (cVectorLift y)
    ((mixedBilin (period (k := k) (I := I)) (corr (embedPotential F))) (cVectorLift x) (cVectorLift y))
  rw [cVector_left_inv, cVector_left_inv] at h
  exact h

omit [CharZero k] in
theorem cVectorLift_basis (i : Option I) :
    cVectorLift (k := k) (I := I) (Pi.single i 1) = (0, LinearMap.proj i) := by
  rw [cVectorLift_apply]
  have h : (fun j ↦ sectionMap (k := k) (I := I) ((Pi.single i 1 : TargetVectors k I) j)) =
      (Pi.single i 1 : SourceVectors k I) := by
    funext j
    by_cases hij : i = j
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · simp [Ne.symm hij]
  rw [h]
  congr 1
  apply LinearMap.ext
  intro z
  rw [row_apply, LinearMap.proj_apply]
  simp [Pi.single_apply, ite_mul]

omit [CharZero k] in
theorem basis_correction (F : P k I) (i j : Option I) :
    correctionScalar F (Pi.single i 1) (Pi.single j 1) =
      -(AddMonoidAlgebra.single 1 1 : Target k I) * specialize (hEntry (embedPotential F) j i) := by
  rw [correctionScalar, cVectorLift_basis, cVectorLift_basis]
  change specialize ((LinearMap.proj i : D k I) (shifted (period (k := k) (I := I))
    (corr (embedPotential F)) (0, LinearMap.proj j))) = _
  simp only [shifted_apply, zero_sub, map_neg, map_smul, LinearMap.proj_apply, corr_basis,
    smul_eq_mul, map_mul, specialize_period, neg_mul]

theorem basis_correction_hessian (F : P k I) (i j : I) :
    correctionScalar F (Pi.single (some i) 1) (Pi.single (some j) 1) =
      AddMonoidAlgebra.single 1 (-(((2 : k)⁻¹) • coordDeriv (R := k) i
        (coordDeriv (R := k) j F))) := by
  rw [basis_correction, reduced_hessian, neg_mul, AddMonoidAlgebra.single_mul_single,
    add_zero, one_mul, AddMonoidAlgebra.single_neg]

#print axioms liftEnd_ι
#print axioms projectEnd_two_lifts
#print axioms basis_correction
#print axioms basis_correction_hessian

end

end HigherReconstruction.CorrectedLiftProduct

