import HigherReconstruction.DiagonalBRTVLiteralOddProjectionToSuspendedCoker31
import HigherReconstruction.DiagonalBRTVLiteralOddStalkConeProjection31

/-! Read the very same native odd cone projection at degree zero,
then apply the original suspended-Coker coordinate identification.
Both actual stalks and the original target arrow are retained. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

open CategoryTheory BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

local notation "OddCoker" => (s.literalShiftCokCoh31 Q)
local notation "SuspendedCoker" => (s.entryCok (Factor.literalSuspendFactor31 Q))
local notation "OriginalOddCone" => (chainCone31 (actualLiteralOddStalkConeInclusion31 s Q))

def actualLiteralOddStalkConeProjectionToSuspended31 :
    OriginalOddCone ⟶ object SuspendedCoker :=
  actualLiteralOddStalkConeProjection31 s Q ≫
    SYStalk.StalkComplex.morphism (M:=OddCoker) (N:=SuspendedCoker)
      (literalSuspendCokerR31 s Q).symm.toLinearMap

theorem actualLiteralOddStalkConeProjectionToSuspended_appZero31
    (u : Q.size.part (P k I) (-1)) :
    (show Chain (OriginalOddCone).cochain (object SuspendedCoker).cochain from
      actualLiteralOddStalkConeProjectionToSuspended31 s Q).app 0
      ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ u,0) =
      (LinearMap.range (Factor.literalSuspendFactor31 Q).d₁).mkQ
        ((Factor.literalSuspendPart31 Q 0 (-1) (by decide)).symm u) := by
  let x : (OriginalOddCone).cochain.X 0 :=
    ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ u,0)
  change (literalSuspendCokerR31 s Q).symm
    ((show Chain (OriginalOddCone).cochain (object OddCoker).cochain from
      actualLiteralOddStalkConeProjection31 s Q).app 0 x) = _
  rw [actualLiteralOddStalkConeProjection31_appZero31]
  change actualLiteralOddProjToSuspendedCokerR31 s Q
    ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ u) = _
  exact actualLiteralOddProjToSuspendedCokerR_mk31 s Q u

#print axioms actualLiteralOddStalkConeProjectionToSuspended31
#print axioms actualLiteralOddStalkConeProjectionToSuspended_appZero31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
