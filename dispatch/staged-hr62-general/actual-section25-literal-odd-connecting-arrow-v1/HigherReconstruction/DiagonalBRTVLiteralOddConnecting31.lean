import HigherReconstruction.DiagonalBRTVLiteralOddStalkConeProjection31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The connecting arrow on the fixed odd literal sequence, in the
actual first localization. Its two legs are the original projection
from the literal cone and the literal signed second projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

local notation "Included" => (s.entryCok Q)
local notation "QuotientCoker" => (s.literalShiftCokCoh31 Q)
local notation "LiteralCone" => (chainCone31 (actualLiteralOddStalkConeInclusion31 s Q))

def actualLiteralOddConnectingOut31 : LiteralCone ⟶ nativeShift31 (object Included) 1 :=
  actualNativeChainConeSourceProjection31 (actualLiteralOddStalkConeInclusion31 s Q)

def actualLiteralOddConnectingConeIso31 [Fintype I] (a : Affine F) :
    (qAc R).obj LiteralCone ≅ (qAc R).obj (object QuotientCoker) := by
  let v := actualLiteralOddStalkConeProjection31 s Q
  letI : IsIso ((qAc R).map v) :=
    qAc_inverts v (actualLiteralOddStalkConeProjection31_quasi31 s Q a)
  exact asIso ((qAc R).map v)

theorem actualLiteralOddConnectingConeIso_hom31 [Fintype I] (a : Affine F) :
    (actualLiteralOddConnectingConeIso31 s Q a).hom =
      (qAc R).map (actualLiteralOddStalkConeProjection31 s Q) := rfl

def actualLiteralOddConnecting31 [Fintype I] (a : Affine F) :
    (qAc R).obj (object QuotientCoker) ⟶
      (qAc R).obj (nativeShift31 (object Included) 1) :=
  (actualLiteralOddConnectingConeIso31 s Q a).inv ≫ (qAc R).map (actualLiteralOddConnectingOut31 s Q)

theorem actualLiteralOddConnecting_read31 [Fintype I] (a : Affine F) :
    (qAc R).map (actualLiteralOddStalkConeProjection31 s Q) ≫
      actualLiteralOddConnecting31 s Q a = (qAc R).map (actualLiteralOddConnectingOut31 s Q) := by
  change (actualLiteralOddConnectingConeIso31 s Q a).hom ≫
      ((actualLiteralOddConnectingConeIso31 s Q a).inv ≫
        (qAc R).map (actualLiteralOddConnectingOut31 s Q)) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

#print axioms actualLiteralOddConnectingOut31
#print axioms actualLiteralOddConnectingConeIso_hom31
#print axioms actualLiteralOddConnecting31
#print axioms actualLiteralOddConnecting_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
