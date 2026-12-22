import HigherReconstruction.JVMarked
import HigherReconstruction.D5GeoChosenCitations

/-!
The parameter is the actual time of the chosen marked germ, not an abstract variable.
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

open ResidueDual ResidueDual.Series PeifferBar.Adjoined.Modifying
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre

namespace MarkedData
variable (T : MarkedData c) (base : Block.RootCondition K)


open PeifferBar IsLocalRing
local notation "R₀" => Local.BaseRing c

local notation "q₀" => build (Disk.separated c)

def timeLift : CechSupport.Lift (T.chosen base).φ q₀ where
  t := Local.time c
  mem := Model.t_max c
  marked := Model.parameter_eq (T.chosen base).φ (T.chosen base).match_disk

theorem timeLift_eq : (T.timeLift base).t = Local.time c := rfl

theorem time_radical :
    letI := Fibre.Frame.reducedScalars (T.chosen base).φ q₀
    (Module.annihilator R₀ (Red K (Disk.Quot c)) ⊔ Ideal.span {Local.time c}).radical =
      (Module.annihilator R₀ (Red K (Disk.Quot c)) ⊔ maximalIdeal R₀).radical := by
  letI : Module.Finite R₀ T.M := T.regularity.1
  exact (T.timeLift base).radical

#print axioms timeLift
#print axioms timeLift_eq
#print axioms time_radical
end MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
