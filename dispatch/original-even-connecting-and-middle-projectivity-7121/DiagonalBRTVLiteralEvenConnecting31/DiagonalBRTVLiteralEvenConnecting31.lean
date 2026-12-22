import HigherReconstruction.DiagonalBRTVLiteralEvenStalkConeProjection31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The connecting arrow starting at the original Coker of Q in the
complementary even sequence. The target is the original odd Coker of
the same Q shifted by one, with the literal native second projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

local notation "OddCoker" => (s.literalShiftCokCoh31 Q)
local notation "EvenMiddle" => (s.actualLiteralEvenFreeCoh31 Q)
local notation "OriginalCoker" => (s.entryCok Q)
local notation "LiteralCone" => (chainCone31 (actualLiteralEvenStalkConeInclusion31 s Q))

def actualLiteralEvenConnectingOut31 : LiteralCone ⟶ nativeShift31 (object OddCoker) 1 :=
  actualNativeChainConeSourceProjection31 (actualLiteralEvenStalkConeInclusion31 s Q)

theorem actualLiteralEvenConnectingOut_app31 (j : ℤ)
    (x : (object EvenMiddle).cochain.X j) (y : (object OddCoker).cochain.X (j+1)) :
    (show Chain (LiteralCone).cochain (nativeShift31 (object OddCoker) 1).cochain from
      actualLiteralEvenConnectingOut31 s Q).app j (x,y) = y :=
  actualNativeChainConeSourceProjection_app31 (actualLiteralEvenStalkConeInclusion31 s Q) j x y

def actualLiteralEvenConnectingConeIso31 [Fintype I] (a : Affine F) :
    (qAc R).obj LiteralCone ≅ (qAc R).obj (object OriginalCoker) := by
  let v := actualLiteralEvenStalkConeProjection31 s Q
  letI : IsIso ((qAc R).map v) :=
    qAc_inverts v (actualLiteralEvenStalkConeProjection31_quasi31 s Q a)
  exact asIso ((qAc R).map v)

theorem actualLiteralEvenConnectingConeIso_hom31 [Fintype I] (a : Affine F) :
    (actualLiteralEvenConnectingConeIso31 s Q a).hom =
      (qAc R).map (actualLiteralEvenStalkConeProjection31 s Q) := rfl

def actualLiteralEvenConnecting31 [Fintype I] (a : Affine F) :
    (qAc R).obj (object OriginalCoker) ⟶
      (qAc R).obj (nativeShift31 (object OddCoker) 1) :=
  (actualLiteralEvenConnectingConeIso31 s Q a).inv ≫
    (qAc R).map (actualLiteralEvenConnectingOut31 s Q)

theorem actualLiteralEvenConnecting_read31 [Fintype I] (a : Affine F) :
    (qAc R).map (actualLiteralEvenStalkConeProjection31 s Q) ≫
      actualLiteralEvenConnecting31 s Q a = (qAc R).map (actualLiteralEvenConnectingOut31 s Q) := by
  change (actualLiteralEvenConnectingConeIso31 s Q a).hom ≫
      ((actualLiteralEvenConnectingConeIso31 s Q a).inv ≫
        (qAc R).map (actualLiteralEvenConnectingOut31 s Q)) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

#print axioms actualLiteralEvenConnectingOut_app31
#print axioms actualLiteralEvenConnectingConeIso_hom31
#print axioms actualLiteralEvenConnecting31
#print axioms actualLiteralEvenConnecting_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
