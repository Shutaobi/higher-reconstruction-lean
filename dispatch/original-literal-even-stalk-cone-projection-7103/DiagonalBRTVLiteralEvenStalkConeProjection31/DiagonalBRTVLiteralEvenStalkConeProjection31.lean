import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVLiteralEvenCoh31

/-! The quotient projection on the actual native cone of this fixed
handed literal Coker inclusion. The known quasi proof reads the literal
stalk slots and consumes only the already specified exact maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

local notation "Included" => (s.literalShiftCokCoh31 Q)
local notation "Middle" => (s.actualLiteralEvenFreeCoh31 Q)
local notation "QuotientCoker" => (s.entryCok Q)

private theorem actualLiteralEvenCohConeComp_zero31 (x : (Included).M) :
    actualLiteralEvenProjR31 s Q (actualLiteralEvenInclR31 s Q x) = 0 :=
  (actualLiteralEvenCoh_exact31 s Q _).2 ⟨x,rfl⟩

def actualLiteralEvenStalkConeInclusion31 : object Included ⟶ object Middle :=
  SYStalk.StalkComplex.morphism (M:=Included) (N:=Middle) (actualLiteralEvenInclR31 s Q)

def actualLiteralEvenStalkConeProjection31 :
    chainCone31 (actualLiteralEvenStalkConeInclusion31 s Q) ⟶ object QuotientCoker :=
  ordinaryStalkConeProjection31 (A:=Included) (B:=Middle) (C:=QuotientCoker)
    (actualLiteralEvenInclR31 s Q) (actualLiteralEvenProjR31 s Q)
    (actualLiteralEvenCohConeComp_zero31 s Q)

theorem actualLiteralEvenStalkConeProjection31_appZero31
    (x : (chainCone31 (actualLiteralEvenStalkConeInclusion31 s Q)).cochain.X 0) :
    (show Chain (chainCone31 (actualLiteralEvenStalkConeInclusion31 s Q)).cochain (object QuotientCoker).cochain from
      actualLiteralEvenStalkConeProjection31 s Q).app 0 x =
      actualLiteralEvenProjR31 s Q (ordinaryStalkCone31_zero (actualLiteralEvenInclR31 s Q) x) :=
  ordinaryStalkConeProjection_zero31 (A:=Included) (B:=Middle) (C:=QuotientCoker)
    (actualLiteralEvenInclR31 s Q) (actualLiteralEvenProjR31 s Q)
    (actualLiteralEvenCohConeComp_zero31 s Q) x

theorem actualLiteralEvenStalkConeProjection31_quasi31 [Fintype I] (a : Affine F) :
    (quasiIso R) (actualLiteralEvenStalkConeProjection31 s Q) :=
  ordinaryStalkConeProjection_quasi31 (A:=Included) (B:=Middle) (C:=QuotientCoker)
    (actualLiteralEvenInclR31 s Q) (actualLiteralEvenProjR31 s Q)
    (actualLiteralEvenCohConeComp_zero31 s Q) (actualLiteralEvenInclR_injective31 s Q a)
    (actualLiteralEvenProjR_surjective31 s Q) (fun y hy => (actualLiteralEvenCoh_exact31 s Q y).mp hy)

#print axioms actualLiteralEvenStalkConeInclusion31
#print axioms actualLiteralEvenStalkConeProjection31_appZero31
#print axioms actualLiteralEvenStalkConeProjection31_quasi31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
