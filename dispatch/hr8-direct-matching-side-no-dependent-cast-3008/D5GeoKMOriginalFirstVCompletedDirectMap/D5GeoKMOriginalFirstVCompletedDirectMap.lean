import D5GeoKMWireSideChangeToMatching
import D5GeoKMOriginalFirstVWireOldLeg
import D5GeoKMOriginalFirstVCompletedWireSide
import D5GeoKMW4NativeSpecialization

/-! The exact old V ring map via the original one-variable presentation
and abstract matched coefficients. No specialized type cast or
dependent RingEquiv has to be elaborated. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open W4Universal HROriginalWireBase WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance directWireBaseRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (EquationIdeal K)
local instance directCompletedBaseRing : CommRing (Local.BaseRing c) :=
  Ideal.Quotient.commRing (Local.equation c)
local instance directCompletedVChartRing : CommRing (KMOverlap.VChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i))

def originalVCompletedFromSide : OriginalVOneVarChart K →+* KMOverlap.VChart c i :=
  sideChangeToMatching (R := HROriginalWireBase.Surface K) (S := Local.BaseRing c)
    (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2) (KMOverlap.actual c i)
    (originalVCompletedSide_eq_actual c i)

def originalOldVNativeCompletedRead : OldVChart K →+* KMOverlap.VChart c i :=
  (originalVCompletedFromSide c i).comp (originalOldVOneVarEquiv (K := K)).toRingHom

#print axioms originalVCompletedFromSide
#print axioms originalOldVNativeCompletedRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
