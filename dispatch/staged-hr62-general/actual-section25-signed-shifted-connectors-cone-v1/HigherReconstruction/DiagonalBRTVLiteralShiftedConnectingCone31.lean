import HigherReconstruction.DiagonalBRTVNativeChainConeShiftIso31
import HigherReconstruction.DiagonalBRTVLiteralOddConnecting31
import HigherReconstruction.DiagonalBRTVLiteralEvenConnecting31

/-! Shift exactly the outgoing raw leg w of each original literal Coker
roof. This preserves each chosen Coker across the two constructions.
The target is written in the actual nested shift; rewriting it as the
single shift r+1 is a deliberately separate stalk comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

abbrev actualLiteralOddShiftedConnectingOut31 (r : ℤ) :
    nativeShift31 (chainCone31 (actualLiteralOddStalkConeInclusion31 s Q)) r ⟶
      nativeShift31 (nativeShift31 (object (s.entryCok Q)) 1) r :=
  actualNativeConeShiftMap31 (actualLiteralOddConnectingOut31 s Q) r

abbrev actualLiteralEvenShiftedConnectingOut31 (r : ℤ) :
    nativeShift31 (chainCone31 (actualLiteralEvenStalkConeInclusion31 s Q)) r ⟶
      nativeShift31 (nativeShift31 (object (s.literalShiftCokCoh31 Q)) 1) r :=
  actualNativeConeShiftMap31 (actualLiteralEvenConnectingOut31 s Q) r

def actualLiteralOddShiftedConnectingConeIso31 (r : ℤ) :
    chainCone31 (actualLiteralOddShiftedConnectingOut31 s Q r) ≅
      nativeShift31 (chainCone31 (actualLiteralOddConnectingOut31 s Q)) r :=
  actualNativeChainConeShiftIso31 (actualLiteralOddConnectingOut31 s Q) r

def actualLiteralEvenShiftedConnectingConeIso31 (r : ℤ) :
    chainCone31 (actualLiteralEvenShiftedConnectingOut31 s Q r) ≅
      nativeShift31 (chainCone31 (actualLiteralEvenConnectingOut31 s Q)) r :=
  actualNativeChainConeShiftIso31 (actualLiteralEvenConnectingOut31 s Q) r

#print axioms actualLiteralOddShiftedConnectingOut31
#print axioms actualLiteralEvenShiftedConnectingOut31
#print axioms actualLiteralOddShiftedConnectingConeIso31
#print axioms actualLiteralEvenShiftedConnectingConeIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
