import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsClosedZero31
import HigherReconstruction.DiagonalBRTVBoundedNativeCone31

/-! The literal four raw native cone columns and projections, on the same K cone. The two degree-zero target maps are genuinely epsilon-linear, not assumed closed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

abbrev actualKoszulCohsConeNativeCycle31 :=
  ofChain (A:=A.base) (B:=B.base) f.val

def actualKoszulCohsConeTargetInRaw31 : Homogeneous B.base (nativeKoszulCone31 f).base 0 :=
  NativeCone31.targetIn (actualKoszulCohsConeNativeCycle31 f).val (actualKoszulCohsConeNativeCycle31 f).property

def actualKoszulCohsConeTargetOutRaw31 : Homogeneous (nativeKoszulCone31 f).base B.base 0 :=
  NativeCone31.targetOut (actualKoszulCohsConeNativeCycle31 f).val (actualKoszulCohsConeNativeCycle31 f).property

def actualKoszulCohsConeSourceInRaw31 : Homogeneous A.base (nativeKoszulCone31 f).base (-1) :=
  NativeCone31.sourceIn (actualKoszulCohsConeNativeCycle31 f).val (actualKoszulCohsConeNativeCycle31 f).property

def actualKoszulCohsConeSourceOutRaw31 : Homogeneous (nativeKoszulCone31 f).base A.base 1 :=
  NativeCone31.sourceOut (actualKoszulCohsConeNativeCycle31 f).val (actualKoszulCohsConeNativeCycle31 f).property

theorem actualKoszulCohsConeTargetIn_mem31 :
    actualKoszulCohsConeTargetInRaw31 f ∈ actualKoszulCohsHom31 B (nativeKoszulCone31 f) 0 := by
  apply (actualKoszulCohsHomZero_mem31 _).mpr
  intro i x
  change (B.action.h i x,0) = (B.action.h i x,A.nativeKoszulShiftH31 1 i 0)
  exact Prod.ext rfl (map_zero (A.nativeKoszulShiftH31 1 i)).symm

theorem actualKoszulCohsConeTargetOut_mem31 :
    actualKoszulCohsConeTargetOutRaw31 f ∈ actualKoszulCohsHom31 (nativeKoszulCone31 f) B 0 := by
  apply (actualKoszulCohsHomZero_mem31 _).mpr
  intro i x
  rfl

#print axioms actualKoszulCohsConeTargetInRaw31
#print axioms actualKoszulCohsConeTargetOutRaw31
#print axioms actualKoszulCohsConeSourceInRaw31
#print axioms actualKoszulCohsConeSourceOutRaw31
#print axioms actualKoszulCohsConeTargetIn_mem31
#print axioms actualKoszulCohsConeTargetOut_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
