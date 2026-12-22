import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVLiteralShiftCohExact31
import HigherReconstruction.DiagonalBRTVLiteralShiftDZeroInjective31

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

local notation "Included" => (s.entryCok Q)
local notation "Middle" => (s.literalShiftFreeCoh31 Q)
local notation "QuotientCoker" => (s.literalShiftCokCoh31 Q)

private theorem actualLiteralOddCohConeComp_zero31 (x : (Included).M) :
    literalShiftProjR31 s Q (literalShiftInclR31 s Q x) = 0 :=
  (literalShiftCoh_exact31 s Q _).2 ⟨x,rfl⟩

def actualLiteralOddStalkConeInclusion31 : object Included ⟶ object Middle :=
  SYStalk.StalkComplex.morphism (M:=Included) (N:=Middle) (literalShiftInclR31 s Q)

def actualLiteralOddStalkConeProjection31 :
    chainCone31 (actualLiteralOddStalkConeInclusion31 s Q) ⟶ object QuotientCoker :=
  ordinaryStalkConeProjection31 (A:=Included) (B:=Middle) (C:=QuotientCoker)
    (literalShiftInclR31 s Q) (literalShiftProjR31 s Q)
    (actualLiteralOddCohConeComp_zero31 s Q)

theorem actualLiteralOddStalkConeProjection31_appZero31
    (x : (chainCone31 (actualLiteralOddStalkConeInclusion31 s Q)).cochain.X 0) :
    (show Chain (chainCone31 (actualLiteralOddStalkConeInclusion31 s Q)).cochain (object QuotientCoker).cochain from
      actualLiteralOddStalkConeProjection31 s Q).app 0 x =
      literalShiftProjR31 s Q (ordinaryStalkCone31_zero (literalShiftInclR31 s Q) x) :=
  ordinaryStalkConeProjection_zero31 (A:=Included) (B:=Middle) (C:=QuotientCoker)
    (literalShiftInclR31 s Q) (literalShiftProjR31 s Q)
    (actualLiteralOddCohConeComp_zero31 s Q) x

theorem actualLiteralOddStalkConeProjection31_quasi31 [Fintype I] (a : Affine F) :
    (quasiIso R) (actualLiteralOddStalkConeProjection31 s Q) :=
  ordinaryStalkConeProjection_quasi31 (A:=Included) (B:=Middle) (C:=QuotientCoker)
    (literalShiftInclR31 s Q) (literalShiftProjR31 s Q)
    (actualLiteralOddCohConeComp_zero31 s Q) (literalShiftInclR_injective31 s Q (actualLiteralShiftDZeroInjective_of_affine31 a Q))
    (literalShiftProjR_surjective31 s Q) (fun y hy => (literalShiftCoh_exact31 s Q y).mp hy)

#print axioms actualLiteralOddStalkConeInclusion31
#print axioms actualLiteralOddStalkConeProjection31_appZero31
#print axioms actualLiteralOddStalkConeProjection31_quasi31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
