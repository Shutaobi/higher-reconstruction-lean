import HigherReconstruction.IEVariance
import HigherReconstruction.IDData
import HigherReconstruction.IFApply
import HigherReconstruction.IFResidue

/-!
# The named IW duality theorem is applied to the actual transpose of the marked D₅ order
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open HHPrimitive FiniteQuotient
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
attribute [local instance] Ordered.scalars Fibre.MF.scalars local_ring noeth
attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

namespace MarkedData
variable (T : MarkedData c)


open PeifferBar IsLocalRing
local notation "R₀" => Local.BaseRing c
local notation "Γ₀" => Module.End (Local.BaseRing c) (Local.BaseRing c × T.M)
local notation "D₀" => Module.Dual (Local.BaseRing c) (Local.BaseRing c × T.M)

variable {E : Type u} [AddCommGroup E] [Module K E] [Module (Local.BaseRing c) E]
  [IsScalarTower K (Local.BaseRing c) E] [Module.Injective (Local.BaseRing c) E]

theorem right_iw (serre : Height.Serre (S K)) (iw : NCCR.IW.Criterion K)
    (seed : Matlis.Seed K (maximalIdeal R₀) E) :
    NCCR.RightMatlisCY R₀ K Γ₀ E := by
  obtain ⟨_,ref,fin,_,_,d,θ,_⟩ := T.data.forget.variance
  letI : Module.Finite R₀ T.M := T.regularity.1
  letI : Module.Finite R₀ (R₀ × T.M) := Fibre.McKay.finite_pair
  letI : Module.Finite R₀ D₀ := fin
  letI : Module.IsReflexive R₀ D₀ := ref
  letI := Height.ambient_noetherian K
  have hc := Affine.complete_germ c
  rw [eq_maximalIdeal (Affine.germ_maximal c)] at hc
  letI : IsAdicComplete (maximalIdeal R₀) R₀ := hc
  exact iw.apply (Height.disk_system K) (Reduction.equation c) (Local.normal_of_serre c serre)
    (Local.dimension c) (Local.field_at_origin c) θ d.2 T.third seed

theorem right_cy (serre : Height.Serre (S K)) (iw : NCCR.IW.Criterion K)
    (seed : Matlis.Seed K (maximalIdeal R₀) E) : NCCR.RightCY K Γ₀ :=
  NCCR.right_cy R₀ K Γ₀ E seed (Local.field_at_origin c) (T.right_iw serre iw seed)

#print axioms right_iw
#print axioms right_cy

end MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

