import HigherReconstruction.DiagonalPointAugmentation

/-!
# The augmented point is degreewise onto on all free graded probes

Lift a single residue row in the weight −n position. Other rows are zero.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
open DiagonalRight DiagonalTower

variable (h0 : constantCoeff F = 0)
   (U : Probe (Coeff k I) (period * put (difference F)))

theorem point_apply (n : ℤ) (z : (hom U.obj (pair hb)).X n) (x : U.space) :
    (((pointMap hb h0).atObj U).app n z).val x = read hb (z.val x) := rfl

set_option maxHeartbeats 500000 in
theorem point_onto (n : ℤ) : Function.Surjective (((pointMap hb h0).atObj U).app n) := by
  classical
  intro y
  let g : (pairFrame hb).idx → U.space →ₗ[S k I] Bar k I :=
    fun i => if i = corner I then y.val else 0
  have hg : ∀ i j, g i (U.frame.b j) ∈ barPart k I (n+(pairFrame hb).w i-U.frame.w j) := by
    intro i j
    unfold g
    split
    · rename_i hi
      subst i
      rw [corner_degree]
      have hj : U.frame.b j ∈ U.obj.part (-U.frame.w j) := by
        rw [U.frame.grade]
        exact basis_mem _ _ _
      rw [show n+offset I-U.frame.w j = -U.frame.w j+n+offset I by omega]
      exact y.property _ _ hj
    · exact Submodule.zero_mem _
  obtain ⟨z,hz⟩ := test_lift U.frame (pairFrame hb) n g hg
  refine ⟨z,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  rw [point_apply]
  have he := hz (corner I) x
  rw [show g (corner I) = y.val by unfold g; rw [if_pos rfl]] at he
  exact he

#print axioms point_apply
#print axioms point_onto
end
end HigherReconstruction.DiagonalPoint
