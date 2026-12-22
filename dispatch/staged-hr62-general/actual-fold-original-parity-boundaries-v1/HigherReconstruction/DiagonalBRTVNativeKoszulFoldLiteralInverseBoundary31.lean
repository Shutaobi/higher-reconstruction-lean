import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralArrows31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRangeInverseLinear31
import HigherReconstruction.DiagonalBRTVFiniteMFLiteralFramedHomotopy31

/-! Explicit primitives for both inverse defects in the original
literal matrix dg category, retaining the identical Fold of f. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open Z2.FiniteMF
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F} {f : A ⟶ B}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
variable (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
set_option maxRecDepth 4800

private abbrev foldLiteralTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg

def foldLiteralInverse31 (L : NativeFoldInverse31 f) :
    (foldLiteralTable31 F).ZMap (foldLiteralLabel31 B hB) (foldLiteralLabel31 A hA) 0 :=
  framedPowerSeriesClosed31 (Q:=foldTotalFiniteMF31 B hB) (T:=foldTotalFiniteMF31 A hA)
    (nativeFoldRangeInv31 L 0) (nativeFoldRangeInv31 L 1)
    (nativeFoldRangeInv_d31 L 0 1 (by decide))
    (nativeFoldRangeInv_d31 L 1 0 (by decide))

def foldLiteralSourceHomotopy31 (L : NativeFoldInverse31 f) :
    ((foldLiteralTable31 F).hom (foldLiteralLabel31 A hA) (foldLiteralLabel31 A hA)).X (-1) :=
  framedPowerSeriesOddRow31 (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 A hA)
    (nativeFoldRangeSourceH31 L 0 1 (by decide)) (nativeFoldRangeSourceH31 L 1 0 (by decide))

def foldLiteralTargetHomotopy31 (L : NativeFoldInverse31 f) :
    ((foldLiteralTable31 F).hom (foldLiteralLabel31 B hB) (foldLiteralLabel31 B hB)).X (-1) :=
  framedPowerSeriesOddRow31 (Q:=foldTotalFiniteMF31 B hB) (T:=foldTotalFiniteMF31 B hB)
    (nativeFoldRangeTargetH31 L 0 1 (by decide)) (nativeFoldRangeTargetH31 L 1 0 (by decide))

theorem foldLiteralSourceHomotopy_d31 (L : NativeFoldInverse31 f) :
    ((foldLiteralTable31 F).hom (foldLiteralLabel31 A hA) (foldLiteralLabel31 A hA)).d (-1)
        (foldLiteralSourceHomotopy31 hA L) =
      (foldLiteralTable31 F).m (zero_add (0:ℤ)) (foldLiteralInverse31 hA hB L).val
        (foldLiteralClosed31 hA hB f).val - (foldLiteralTable31 F).id (foldLiteralLabel31 A hA) := by
  rw [foldLiteralSourceHomotopy31,framedPowerSeriesOddRow_d31]
  change framedPowerSeriesRow31 (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 A hA)
    ((foldParityRangeD31 A 1 0 (by decide)).comp (nativeFoldRangeSourceH31 L 0 1 (by decide)) +
      (nativeFoldRangeSourceH31 L 1 0 (by decide)).comp (foldParityRangeD31 A 0 1 (by decide)))
    ((foldParityRangeD31 A 0 1 (by decide)).comp (nativeFoldRangeSourceH31 L 1 0 (by decide)) +
      (nativeFoldRangeSourceH31 L 0 1 (by decide)).comp (foldParityRangeD31 A 1 0 (by decide))) = _
  rw [nativeFoldRangeInv_source_linear31 L 0 1 (by decide) (by decide),
    nativeFoldRangeInv_source_linear31 L 1 0 (by decide) (by decide),
    framedPowerSeriesRow_sub31]
  rw [framedPowerSeriesRow_comp31
      (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 B hB) (V:=foldTotalFiniteMF31 A hA)
      (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
      (nativeFoldRangeInv31 L 0) (nativeFoldRangeInv31 L 1),
    framedPowerSeriesRow_id31]

theorem foldLiteralTargetHomotopy_d31 (L : NativeFoldInverse31 f) :
    ((foldLiteralTable31 F).hom (foldLiteralLabel31 B hB) (foldLiteralLabel31 B hB)).d (-1)
        (foldLiteralTargetHomotopy31 hB L) =
      (foldLiteralTable31 F).id (foldLiteralLabel31 B hB) -
        (foldLiteralTable31 F).m (zero_add (0:ℤ)) (foldLiteralClosed31 hA hB f).val
          (foldLiteralInverse31 hA hB L).val := by
  rw [foldLiteralTargetHomotopy31,framedPowerSeriesOddRow_d31]
  change framedPowerSeriesRow31 (Q:=foldTotalFiniteMF31 B hB) (T:=foldTotalFiniteMF31 B hB)
    ((foldParityRangeD31 B 1 0 (by decide)).comp (nativeFoldRangeTargetH31 L 0 1 (by decide)) +
      (nativeFoldRangeTargetH31 L 1 0 (by decide)).comp (foldParityRangeD31 B 0 1 (by decide)))
    ((foldParityRangeD31 B 0 1 (by decide)).comp (nativeFoldRangeTargetH31 L 1 0 (by decide)) +
      (nativeFoldRangeTargetH31 L 0 1 (by decide)).comp (foldParityRangeD31 B 1 0 (by decide))) = _
  rw [nativeFoldRangeInv_target_linear31 L 0 1 (by decide) (by decide),
    nativeFoldRangeInv_target_linear31 L 1 0 (by decide) (by decide),
    framedPowerSeriesRow_sub31]
  rw [framedPowerSeriesRow_comp31
      (Q:=foldTotalFiniteMF31 B hB) (T:=foldTotalFiniteMF31 A hA) (V:=foldTotalFiniteMF31 B hB)
      (nativeFoldRangeInv31 L 0) (nativeFoldRangeInv31 L 1)
      (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1),
    framedPowerSeriesRow_id31]

#print axioms foldLiteralInverse31
#print axioms foldLiteralSourceHomotopy_d31
#print axioms foldLiteralTargetHomotopy_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
