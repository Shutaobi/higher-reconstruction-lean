import HigherReconstruction.DiagonalWickRestriction
import HigherReconstruction.CorrectedLiftProduct

/-!
# Independent rows of the completed mixed bilinear form

Each row reads a corrected coefficient on the first word and the
shifted creation coefficient on the second. On corrected letters the
second test specializes to −½ Hess(F), including the zero row.
-/
namespace HigherReconstruction.DiagonalWick
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open KoszulWick KoszulHessianProduct
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (F : P k I)

def sel (i : Option I) : Module.Dual (S k I) (MixedVectors k I) :=
  (LinearMap.proj i).comp (dualCoordinates.toLinearMap.comp (LinearMap.snd _ _ _))

def test (i : Option I) : Module.Dual (S k I) (MixedVectors k I) :=
  (LinearMap.proj i).comp (shifted period (corr (embedPotential F)))

def order (I : Type*) [Fintype I] : List (Option I) := Finset.univ.toList

omit [CharZero k] in
theorem rows_mixed (x : MixedVectors k I) :
    rows x (channels sel (test F) (order I)) = mixedBilin period (corr (embedPotential F)) x := by
  rw [rows_sum]
  simp only [channels,order,List.map_map,Function.comp_apply,Finset.sum_map_toList]
  apply LinearMap.ext
  intro y
  rw [LinearMap.sum_apply]
  have h : row (dualCoordinates x.2) = x.2 := dualCoordinates.symm_apply_apply x.2
  let z := shifted period (corr (embedPotential F)) y
  change (∑ i, dualCoordinates x.2 i * z i) = x.2 z
  rw [← row_apply,h]

def scale (k I : Type*) [Field k] : Target k I :=
  AddMonoidAlgebra.single 0 (-(MvPowerSeries.C ((2 : k)⁻¹) : P k I))

def targetRow : Option I → Module.Dual (Target k I) (TargetVectors k I)
  | none => 0
  | some i => hessRow (deriv (k := k)) (diagonalWeight F) (scale k I) i

omit [CharZero k] in
theorem sel_project (i : Option I) (v : MixedVectors k I) :
    cVectorProject v i = specialize (sel i v) := rfl

theorem rows_basis (i j : Option I) :
    targetRow F i (Pi.single j 1) = specialize (test F i (cVectorLift (Pi.single j 1))) := by
  have ht : specialize (test F i (cVectorLift (Pi.single j 1))) =
      correctionScalar F (Pi.single i 1) (Pi.single j 1) := by
    rw [correctionScalar,cVectorLift_basis i]
    rfl
  rw [ht]
  cases i with
  | none =>
    rw [basis_correction,targetRow,LinearMap.zero_apply]
    cases j <;> simp [hEntry]
  | some i =>
    cases j with
    | none =>
      rw [basis_correction,targetRow,hessRow,LinearMap.smul_apply,row_basis]
      simp [discard0,hEntry]
    | some j =>
      rw [basis_correction_hessian,targetRow,hessRow,LinearMap.smul_apply,row_basis]
      simp only [discard0,diagonalWeight,deriv,periodicDeriv_single,scale,smul_eq_mul,
        AddMonoidAlgebra.single_mul_single,zero_add,neg_mul,Algebra.smul_def,
        MvPowerSeries.algebraMap_apply]
      rfl

theorem rows_all (i : Option I) (v : TargetVectors k I) :
    targetRow F i v = specialize (test F i (cVectorLift v)) := by
  rw [pi_eq_sum_univ' v,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smulₛₗ,map_smul,smul_eq_mul,smul_eq_mul,map_mul,
    specialize_section,rows_basis]

#print axioms rows_mixed
#print axioms rows_basis
#print axioms rows_all
end
end HigherReconstruction.DiagonalWick
