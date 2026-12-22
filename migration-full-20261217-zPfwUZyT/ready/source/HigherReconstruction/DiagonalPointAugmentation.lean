import HigherReconstruction.DiagonalPointRow
import HigherReconstruction.DiagonalRightPost

/-!
# The natural augmentation out of the mixed point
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
open KoszulExteriorCone DiagonalRight

theorem contraction_zero (T : Small (S k I) I →ₗ[S k I] S k I)
    (a : I → Coeff k I) (ha : ∀ i, a i ∈ maximal k I) (x : Small (S k I) I) :
    modI k I (T (contract (rowAll (fun i => put (a i))) x)) = 0 := by
  rw [rowAll,map_sum,LinearMap.sum_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,LinearMap.smul_apply,map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem put (ha i)))

set_option maxHeartbeats 520000 in
theorem read_d (f : End (Coeff k I) I) : read hb ((pair hb).D f) = 0 := by
  rw [read_apply]
  let o := omegaForm (S k I) I
  change modI k I (aug (point b z 1 (f o) - parity f (point b y ratio o))) = 0
  have hz : ∀ i : I, (z i : Coeff k I) ∈ maximal k I := fun i =>
    (zero_box _).mpr (constantCoeff_X _)
  have hy : ∀ i : I, (y i : Coeff k I) ∈ maximal k I := fun i =>
    (zero_box _).mpr (constantCoeff_X _)
  have h1 := contraction_zero (aug (R := S k I) (V := I → S k I)).toLinearMap z hz (f o)
  have h2 := contraction_zero ((aug (R := S k I) (V := I → S k I)).toLinearMap.comp
    (parity f)) y hy o
  rw [map_sub,map_sub,point,point,factorization,factorization,
    LinearMap.add_apply,LinearMap.add_apply,wedge_apply,wedge_apply,map_add,map_mul,aug_ι,
    zero_mul,add_zero,show ExteriorAlgebra.ι (S k I) (vector b y ratio) * o = 0 from omega_left _,
    add_zero]
  exact sub_eq_zero.mpr (h1.trans h2.symm)

variable (h0 : constantCoeff F = 0)

set_option maxHeartbeats 520000 in
def pointMap : Natural (rep (pair hb)) (rep (residue F h0 (offset I))) :=
  postMap _ _ (read hb) (by
    intro n x hx
    have ht := test_mem (pairFrame hb) (corner I) n x hx
    rw [corner_degree] at ht
    exact ht)
    (fun x => (read_d hb x).symm)

#print axioms read_d
#print axioms pointMap
end
end HigherReconstruction.DiagonalPoint
