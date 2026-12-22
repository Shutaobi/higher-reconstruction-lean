import HigherReconstruction.DiagonalBRTVNativeChainConeSourceQAcRetainedFill31
import HigherReconstruction.DiagonalBRTVLiteralOddConnecting31
import HigherReconstruction.DiagonalBRTVLiteralEvenConnecting31

/-! Downward lift through the two original literal Coker connecting maps,
conditional on the actual nullhomotopy at the displayed source
quasi roof. Neither the same input stalk M nor the roof is changed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddConnecting_retainedSourceFill31 [Fintype I] (a : Affine F)
    (M : Coh R) {U : BoundedCoh R} (p : U ⟶ object M) (hp : (quasiIso R) p)
    (g : U ⟶ nativeShift31 (object (s.entryCok Q)) 1)
    (x : (qAc R).obj (object M) ⟶ (qAc R).obj (nativeShift31 (object (s.entryCok Q)) 1))
    (hx : (qAc R).map p ≫ x = (qAc R).map g)
    (hn : ActualNativeConeSourceObstructionNull31 (actualLiteralOddStalkConeInclusion31 s Q) g) :
    ∃ (b₀ : U ⟶ object (s.literalShiftCokCoh31 Q))
      (b : (qAc R).obj (object M) ⟶ (qAc R).obj (object (s.literalShiftCokCoh31 Q))),
      (qAc R).map p ≫ b = (qAc R).map b₀ ∧ b ≫ actualLiteralOddConnecting31 s Q a = x :=
  actualNativeChainConeSource_qAcConnectorFill_retains31 (actualLiteralOddStalkConeInclusion31 s Q)
    (actualLiteralOddStalkConeProjection31 s Q) (actualLiteralOddConnecting31 s Q a)
    (actualLiteralOddConnecting_read31 s Q a) p hp g x hx hn

theorem actualLiteralEvenConnecting_retainedSourceFill31 [Fintype I] (a : Affine F)
    (M : Coh R) {U : BoundedCoh R} (p : U ⟶ object M) (hp : (quasiIso R) p)
    (g : U ⟶ nativeShift31 (object (s.literalShiftCokCoh31 Q)) 1)
    (x : (qAc R).obj (object M) ⟶ (qAc R).obj (nativeShift31 (object (s.literalShiftCokCoh31 Q)) 1))
    (hx : (qAc R).map p ≫ x = (qAc R).map g)
    (hn : ActualNativeConeSourceObstructionNull31 (actualLiteralEvenStalkConeInclusion31 s Q) g) :
    ∃ (b₀ : U ⟶ object (s.entryCok Q))
      (b : (qAc R).obj (object M) ⟶ (qAc R).obj (object (s.entryCok Q))),
      (qAc R).map p ≫ b = (qAc R).map b₀ ∧ b ≫ actualLiteralEvenConnecting31 s Q a = x :=
  actualNativeChainConeSource_qAcConnectorFill_retains31 (actualLiteralEvenStalkConeInclusion31 s Q)
    (actualLiteralEvenStalkConeProjection31 s Q) (actualLiteralEvenConnecting31 s Q a)
    (actualLiteralEvenConnecting_read31 s Q a) p hp g x hx hn

#print axioms actualLiteralOddConnecting_retainedSourceFill31
#print axioms actualLiteralEvenConnecting_retainedSourceFill31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
