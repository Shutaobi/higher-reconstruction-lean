import D5GeoKMW4ActualDenseEquiv
import D5GeoKMW4UniversalLocalizationInjective

/-! Equality of kernels of the two *affine universal* W4 readings.
This is not a scheme embedding, base-change-of-closure theorem, or
identification of the manuscript's actual global X_c. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance denseKernelE4Ring : CommRing (E4 K) := Ideal.Quotient.commRing (pivotIdeal K)
local instance denseKernelE4Module : Module (E4 K) (E4 K) :=
  @Semiring.toModule (E4 K) (Ideal.Quotient.semiring (pivotIdeal K))
local instance denseKernelE4Action : DistribMulAction (E4 K) (E4 K) :=
  (denseKernelE4Module K).toDistribMulAction
local instance denseKernelOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance denseKernelOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance denseKernelOldAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (denseKernelOldModule K).toDistribMulAction

theorem universal_w4_dense_sigma_injective : Function.Injective (w4DenseSigma K) := by
  intro a b h
  have hEq : (universal_w4_actual_dense_equiv K) (algebraMap (E4 K) (E4Dense K) a) =
      (universal_w4_actual_dense_equiv K) (algebraMap (E4 K) (E4Dense K) b) := by
    change w4DenseToOld K (algebraMap (E4 K) (E4Dense K) a) =
      w4DenseToOld K (algebraMap (E4 K) (E4Dense K) b)
    simpa only [w4DenseToOld, IsLocalization.Away.lift_eq] using h
  exact (universal_w4_localization_injective K) ((universal_w4_actual_dense_equiv K).injective hEq)

theorem universal_w4_exact_dense_kernel :
    RingHom.ker (w4ActualDenseGamma K) = RingHom.ker (ambientToE4 K) := by
  refine le_antisymm ?_ (universal_w4_kernel_le_actual_dense K)
  intro z hz
  apply RingHom.mem_ker.mpr
  apply universal_w4_dense_sigma_injective K
  have h := RingHom.mem_ker.mp hz
  rw [universal_w4_actual_dense_factorization K] at h
  change w4DenseSigma K (ambientToE4 K z) = 0 at h
  simpa only [map_zero] using h

#print axioms universal_w4_dense_sigma_injective
#print axioms universal_w4_exact_dense_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
