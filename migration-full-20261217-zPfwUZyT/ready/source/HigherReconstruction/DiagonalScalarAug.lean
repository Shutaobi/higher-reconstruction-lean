import HigherReconstruction.DiagonalScalarReduction
import HigherReconstruction.DiagonalExteriorPeak

/-!
# The actual exterior-degree-zero projection and restriction to the diagonal
-/
namespace HigherReconstruction.DiagonalScalar
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedDiagonalRegularity
open DiagonalWeights DiagonalRegularCAR DiagonalCurved DiagonalRect DiagonalExterior
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi DiagonalMixed DiagonalEnd
variable [CharZero k] (F : MvPowerSeries I (Periodic k))
    (U : Probe (Coeff k I) (period * put (difference F)))
open KoszulExteriorCone ExteriorFiniteBasis

abbrev vacuumIdx (I : Type*) [Fintype I] := vacuum (Fintype.card (Option I))

def read (k I : Type*) [Field k] [Fintype I] :
    Ext (S k I) (V k I) →ₗ[S k I] Target k I := (spec k I).comp aug.toLinearMap

omit [CharZero k] in
theorem read_apply (x : Ext (S k I) (V k I)) :
    read k I x = specialize (aug x) := rfl

theorem selected (x : Ext (S k I) (V k I)) :
    test (diagonalFrame F) (vacuumIdx I) x = read k I x := by
  rw [test_apply]
  exact congrArg (spec k I) (aug_coord x)

theorem vacuum_degree : (diagonalFrame F).w (vacuumIdx I) = 0 := vacuum_weight _

theorem read_degree (n : ℤ) (x : Ext (S k I) (V k I))
    (hx : x ∈ (diagonal F).part n) : read k I x ∈ (scalarTarget F).part n := by
  have h := test_mem (diagonalFrame F) (vacuumIdx I) n x hx
  rw [selected,vacuum_degree,add_zero] at h
  exact h

omit [CharZero k] in
theorem read_d (x : Ext (S k I) (V k I)) : read k I (DDelta F x) = 0 := by
  rw [read_apply,DDelta,factorization,LinearMap.add_apply,wedge_apply,map_add,map_mul,
    aug_ι,zero_mul,add_zero,aDot,KoszulHessian.row,map_sum,LinearMap.sum_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul,specialize_axis,zero_mul]

def projection : Natural (rep (diagonal F)) (rep (scalarTarget F)) :=
  postMap _ _ (read k I) (read_degree F) (fun x => (read_d F x).symm)

theorem projection_apply (n : ℤ) (z : (hom U.obj (diagonal F)).X n) (x : U.space) :
    (((projection F).atObj U).app n z).val x = read k I (z.val x) := rfl

#print axioms selected
#print axioms read_d
#print axioms projection
end
end HigherReconstruction.DiagonalScalar
