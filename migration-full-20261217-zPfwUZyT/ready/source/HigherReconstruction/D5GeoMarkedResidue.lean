import HigherReconstruction.GVSurface
import HigherReconstruction.D5GeoDiskUnrolled
import HigherReconstruction.D5GeoClosedPoint
import HigherReconstruction.GLTriple

/-! The residue field of the concrete germ, with its given k-map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Transfer
open Edge Disk GenericDoubleRoot Singular Affine
attribute [local instance] Disk.Ordered.scalars Disk.tower
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction
attribute [local instance] Fibre.MF.scalars

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

theorem residual (c : K) :
    Function.Surjective (algebraMap K (Local.BaseRing c ⧸ IsLocalRing.maximalIdeal (Local.BaseRing c))) := by
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Affine.residue c a,?_⟩
  change Ideal.Quotient.mk _ (algebraMap K (Local.BaseRing c) (Affine.residue c a)) =
    Ideal.Quotient.mk _ a
  apply Ideal.Quotient.eq.mpr
  change ¬ IsUnit _
  intro h
  have e := (h.map (Affine.residue c)).ne_zero
  apply e
  rw [map_sub]
  change MvPowerSeries.constantCoeff (MvPowerSeries.C (Affine.residue c a) : S K) -
    Affine.residue c a=0
  rw [MvPowerSeries.constantCoeff_C,sub_self]

theorem t_max (c : K) : Local.time c ∈ IsLocalRing.maximalIdeal (Local.BaseRing c) :=
  Local.in_maximal c _ (List.mem_cons_self)


end Model
end Reduction
end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
