import HigherReconstruction.DiagonalPointLift
import HigherReconstruction.DiagonalCornerKernel

/-!
# The actual point represents the shifted residue on every finite free curved probe

This proves the quasi-isomorphism directly at the top-column coefficient;
it does not assume a duality or acyclicity theorem for Y.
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

theorem point_kernel [DecidableEq I] (n : ℤ) (z : (hom U.obj (pair hb)).X n) :
    ((pointMap hb h0).atObj U).app n z = 0 ↔ z ∈ (system hb U.obj).kernel (order I) n := by
  rw [kernel_iff hb U.obj U.frame]
  constructor
  · intro h x
    rw [← point_apply hb h0 U n z x,h]
    rfl
  · exact fun h => Subtype.ext (LinearMap.ext h)

set_option maxHeartbeats 480000 in
theorem point_cover : Cover ((pointMap hb h0).atObj U) := by
  classical
  refine ⟨point_onto hb h0 U,?_⟩
  intro n x hx hk
  obtain ⟨z,hz,hkz⟩ := (system hb U.obj).kernel_exact (homBasis U.frame (pairFrame hb))
    (order I) order_nodup n x hx ((point_kernel hb h0 U _ x).mp hk)
  exact ⟨z,hz,(point_kernel hb h0 U _ z).mpr hkz⟩

theorem point_quasi : (pointMap hb h0).QuasiIso :=
  fun V => (point_cover hb h0 V).quasi

#print axioms point_kernel
#print axioms point_cover
#print axioms point_quasi
end
end HigherReconstruction.DiagonalPoint
