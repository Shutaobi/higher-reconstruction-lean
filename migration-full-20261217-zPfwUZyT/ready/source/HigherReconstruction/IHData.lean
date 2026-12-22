import HigherReconstruction.IFData
import HigherReconstruction.IHWitness

/-!
# Invoke the named IW theorem for the actual marked order and our chosen injective hull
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

def hull (c : K) : Matlis.Hull.Witness K (Local.BaseRing c) :=
  Matlis.Hull.build (Local.field_at_origin c)

theorem actual_iw (serre : Height.Serre (S K)) (iw : NCCR.IW.Criterion K) :
    NCCR.RightMatlisCY R₀ K Γ₀ (hull c).E :=
  T.right_iw serre iw (hull c).seed

theorem actual_cy (serre : Height.Serre (S K)) (iw : NCCR.IW.Criterion K) :
    NCCR.RightCY K Γ₀ :=
  T.right_cy serre iw (hull c).seed

#print axioms hull
#print axioms actual_iw
#print axioms actual_cy

end MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

