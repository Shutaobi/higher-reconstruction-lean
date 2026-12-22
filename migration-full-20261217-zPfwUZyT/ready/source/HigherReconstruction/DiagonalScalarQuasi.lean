import HigherReconstruction.DiagonalScalarKernel

/-!
# Exterior-degree-zero restriction Δ → T is a quasi-isomorphism of represented modules

The full regular sequence over the completed coefficient ring was verified
directly, as were CAR generation, projection onto the vacuum, and all probe
lifts. No injective or compact-resolution theorem enters here.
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

set_option maxHeartbeats 500000 in
theorem projection_onto (n : ℤ) : Function.Surjective (((projection F).atObj U).app n) := by
  classical
  intro y
  let g : (diagonalFrame F).idx → U.space →ₗ[S k I] Target k I :=
    fun i => if i = vacuumIdx I then y.val else 0
  have hg : ∀ i j, g i (U.frame.b j) ∈ monoSpace k I (n+(diagonalFrame F).w i-U.frame.w j) := by
    intro i j
    unfold g
    split
    · rename_i hi
      subst i
      rw [vacuum_degree]
      have hj : U.frame.b j ∈ U.obj.part (-U.frame.w j) := by
        rw [U.frame.grade]
        exact basis_mem _ _ _
      rw [show n+0-U.frame.w j = -U.frame.w j+n by omega]
      exact y.property _ _ hj
    · exact Submodule.zero_mem _
  obtain ⟨z,hz⟩ := test_lift U.frame (diagonalFrame F) n g hg
  refine ⟨z,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  rw [projection_apply,← selected F]
  have he := hz (vacuumIdx I) x
  rw [show g (vacuumIdx I) = y.val by unfold g; rw [if_pos rfl]] at he
  exact he


theorem projection_kernel [DecidableEq I] (n : ℤ) (z : (hom U.obj (diagonal F)).X n) :
    ((projection F).atObj U).app n z = 0 ↔ z ∈ (system F U).kernel (allAxes I) n := by
  rw [kernel_iff F U]
  constructor
  · intro h x
    rw [← projection_apply F U n z x,h]
    rfl
  · exact fun h => Subtype.ext (LinearMap.ext h)

set_option maxHeartbeats 480000 in
theorem projection_cover : Cover ((projection F).atObj U) := by
  classical
  refine ⟨projection_onto F U,?_⟩
  intro n x hx hk
  obtain ⟨z,hz,hkz⟩ := (system F U).kernel_exact (homBasis U.frame (diagonalFrame F))
    (allAxes I) axes_nodup all_regular n x hx ((projection_kernel F U _ x).mp hk)
  exact ⟨z,hz,(projection_kernel F U _ z).mpr hkz⟩

theorem projection_quasi : (projection F).QuasiIso :=
  fun V => (projection_cover F V).quasi

#print axioms projection_kernel
#print axioms projection_cover
#print axioms projection_quasi
end
end HigherReconstruction.DiagonalScalar
