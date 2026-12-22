import HigherReconstruction.DiagonalBRTVActualNativeWordSES31
import HigherReconstruction.DiagonalBRTVStrictConePostTarget31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeFirst31

/-! The genuine full singular Yoneda model represents the same PV SES.
Transport the finite strong split cone and then the literal cone
augmentation. Use the proved native CW73 witness inside the strict evaluator;
this does not assume Θ is fully faithful. The target is the hom-universe
lift of the actual SY table, not the previously selected abstract S. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open FiniteQuotient
open BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31 SYStalk.CWArityRows31
open TableHomLift31 (liftTable)
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
local notation "Kₚ" => nativePerfectK31 R
local notation "SY" => liftTable (actualSYTable31 k (R:=R))
local notation "G" => actualSYWordNativeFirstLiftStrict31 k (R:=R)

theorem actualSYWordNativeFirstLift_chain_val31 {A B : BoundedCoh R} (f : A ⟶ B) :
    ((G).mapClosedZero31 (nativeWordChainCycle31 k Kₚ f)).val =
      ULift.up (actualSYThetaOnZero31 k Kₚ A B 0 (ULift.up (ofChain (A:=A) (B:=B) f).val)) := by
  change ULift.up (actualSYWordEval31 k (actualCW73FirstDerivedHomInvariant31 k (R:=R)) A B 0
    (nativeWordChainCycle31 k Kₚ f).val) =
      ULift.up (actualSYThetaOnZero31 k Kₚ A B 0 (ULift.up (ofChain (A:=A) (B:=B) f).val))
  rw [nativeWordChainCycle_val31, actualSYWordEval_zero31]

variable [IsLocalRing R] {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)
local notation "Kα" => object (actualOriginalPVKernelCoh31 s h hb)
local notation "Cα" => object (s.cokernel (PointRecovery.point hb))
local notation "Rα" => object (Coh.residue R)
local notation "Inc" => actualNativeSESInclusion31 s h hb
local notation "Aug" => actualNativeSESProjection31 s h hb

private def actualNativeSESStrongWordSplit31 :
    Table.SplitConeMatrix31 (nativeWordRawChainConeTest31 k Kₚ Inc) :=
  let v := ofChain (A:=Kα) (B:=Cα) Inc
  (nativeBoundedZeroIngress31 k Kₚ).pushSplit (nativeBoundedZeroConeSplit31 k Kₚ v.val v.property)

def actualFullSYSES31 : (SY).Test Kα Cα Rα :=
  (G).pushConePostTarget31 (nativeWordRawChainConeTest31 k Kₚ Inc) (nativeWordChainCycle31 k Kₚ Aug)

theorem actualFullSYSES_represents31 : (actualFullSYSES31 s h hb).represents :=
  (G).pushConePostTarget_represents31 (actualNativeSESStrongWordSplit31 s h hb)
    (nativeWordChainCycle31 k Kₚ Aug)
    (nativeWordChainCycle_invertible_of_quasi31 k Aug (actualNativeSESProjection_quasi31 s h hb))

theorem actualFullSYSES_f31 :
    (actualFullSYSES31 s h hb).f = (G).mapClosedZero31 (nativeWordChainCycle31 k Kₚ Inc) :=
  congrArg (fun v : (nativeWordTable31 k Kₚ).ZMap Kα Cα 0 => (G).mapClosedZero31 v)
    (actualNativeWordSES_inclusion31 s h hb)

theorem actualFullSYSES_i31 :
    (actualFullSYSES31 s h hb).i =
      (G).mapClosedZero31 (nativeWordChainCycle31 k Kₚ (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)) :=
  ((G).pushConePostTarget_i31 (nativeWordRawChainConeTest31 k Kₚ Inc) (nativeWordChainCycle31 k Kₚ Aug)).trans
    (congrArg (fun v : (nativeWordTable31 k Kₚ).ZMap Cα Rα 0 => (G).mapClosedZero31 v)
      (actualNativeWordSES_alpha31 s h hb))

theorem actualFullSYSES_f_literalTheta31 :
    (actualFullSYSES31 s h hb).f.val =
      ULift.up (actualSYThetaOnZero31 k Kₚ Kα Cα 0 (ULift.up (ofChain (A:=Kα) (B:=Cα) Inc).val)) :=
  (congrArg Subtype.val (actualFullSYSES_f31 s h hb)).trans (actualSYWordNativeFirstLift_chain_val31 Inc)

theorem actualFullSYSES_i_literalTheta31 :
    (actualFullSYSES31 s h hb).i.val =
      ULift.up (actualSYThetaOnZero31 k Kₚ Cα Rα 0 (ULift.up
        (ofChain (A:=Cα) (B:=Rα) (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)).val)) :=
  (congrArg Subtype.val (actualFullSYSES_i31 s h hb)).trans
    (actualSYWordNativeFirstLift_chain_val31 (SYStalk.SelectedFirstLocalization.selectedArrow s h hb))

#print axioms actualSYWordNativeFirstLift_chain_val31
#print axioms actualFullSYSES31
#print axioms actualFullSYSES_represents31
#print axioms actualFullSYSES_f31
#print axioms actualFullSYSES_i31
#print axioms actualFullSYSES_f_literalTheta31
#print axioms actualFullSYSES_i_literalTheta31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
