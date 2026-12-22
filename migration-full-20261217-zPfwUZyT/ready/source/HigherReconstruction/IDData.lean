import HigherReconstruction.IDDimension
import HigherReconstruction.D5GeoAdjoinedPair

/-!
# The actual order for the point-orbit comparison, without a global dimension hypothesis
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


theorem third :
    ThirdProjective (Module.End (Local.BaseRing c) (Local.BaseRing c × T.M))ᵐᵒᵖ :=
  T.data.third T.mckay T.p

theorem third_with_label (base : Block.RootCondition K) :
    ThirdProjective (Module.End (Local.BaseRing c) (Local.BaseRing c × T.M))ᵐᵒᵖ ∧
    T.α base = (Standard.actual K).symm.trans
      ((T.chosen base).φ.trans (φ c).iso) ∧
    ∀ i, T.α base (Standard.actual K (T.s.vertex i)) = Disk.vertex (Weyl.diskArc (0:K)) i :=
  ⟨(T.chosen base).U.end_dimension (T.chosen base).q T.regularity
    (T.chosen base).match_disk T.p T.mckay (T.chosen base).e,
    rfl,T.zero_vertex base⟩

#print axioms third
#print axioms third_with_label

end MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

