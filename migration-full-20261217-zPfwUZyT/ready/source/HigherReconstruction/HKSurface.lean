import HigherReconstruction.GTActual
import HigherReconstruction.FKVariable
import HigherReconstruction.FKNoeth
import HigherReconstruction.FJQuotient

/-!
# The central surface is an actual quotient of the three-parameter regular ambient ring
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

set_option maxRecDepth 8000
set_option maxHeartbeats 5500000


open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

open Chart IsLocalRing

def axisEquiv : Axis ≃ Fin 3 where
  toFun
    | .x => 0
    | .u => 1
    | .z => 2
  invFun i := if i=0 then .x else if i=1 then .u else .z
  left_inv := by rintro (_|_|_) <;> rfl
  right_inv := by intro i;fin_cases i <;> rfl

omit [CharZero K] in
theorem central_local : IsLocalRing (centralRing K) := by
  apply Depth.quotient_local
  change ¬ IsUnit (Surface.surf : Ring3 K)
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp [Surface.surf]

omit [CharZero K] in
theorem ring3_noeth : IsNoetherianRing (Ring3 K) := by
  letI := Fintype.ofFinite Axis
  exact Series.finite_noetherian K Axis

omit [CharZero K] in
theorem ring3_params : Depth.Parameters (Ring3 K) (2+1) := by
  letI := Fintype.ofFinite Axis
  have c := Fintype.card_congr axisEquiv
  rw [Fintype.card_fin] at c
  simpa only [c] using Series.ambient K Axis

#print axioms central_local
#print axioms ring3_noeth
#print axioms ring3_params

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

