import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31
import HigherReconstruction.DiagonalBRTVFiniteMFLiteralFramedProducts31

/-! The actual bounded Koszul Fold on termwise projectives, on
the original literal MF labels and genuine strict degree-zero arrows. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31

open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open Z2.FiniteMF
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B C : KoszulBounded31 F}
set_option maxRecDepth 4300

omit [Fintype I] in
theorem foldParityRangeMap_id31 (A : KoszulBounded31 F) (p : ℤ) :
    foldParityRangeMap31 (𝟙 A) p = LinearMap.id :=
  LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun (foldTotalMap_id31 A) z.val)

omit [Fintype I] in
theorem foldParityRangeMap_comp31 (f : A ⟶ B) (g : B ⟶ C) (p : ℤ) :
    foldParityRangeMap31 (f ≫ g) p = (foldParityRangeMap31 g p).comp (foldParityRangeMap31 f p) :=
  LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun (foldTotalMap_comp31 f g) z.val)

def foldLiteralLabel31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) : Z2.Label F :=
  framedPowerSeriesLabel31 (foldTotalFiniteMF31 A hA)

def foldLiteralClosed31
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
    (f : A ⟶ B) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap
      (foldLiteralLabel31 A hA) (foldLiteralLabel31 B hB) 0 :=
  framedPowerSeriesClosed31 (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 B hB)
    (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
    (foldParityRangeMap_d31 f 0 1 (by decide)).symm
    (foldParityRangeMap_d31 f 1 0 (by decide)).symm

theorem foldLiteralClosed_id31
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    (foldLiteralClosed31 hA hA (𝟙 A)).val =
      (Z2.literal (algebraMap k (P k I)) F).dg.id (foldLiteralLabel31 A hA) := by
  change framedPowerSeriesRow31 (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 A hA)
    (foldParityRangeMap31 (𝟙 A) 0) (foldParityRangeMap31 (𝟙 A) 1) = _
  rw [foldParityRangeMap_id31,foldParityRangeMap_id31]
  exact framedPowerSeriesRow_id31 (foldTotalFiniteMF31 A hA)

theorem foldLiteralClosed_comp31
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
    (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))
    (f : A ⟶ B) (g : B ⟶ C) :
    (foldLiteralClosed31 hA hC (f ≫ g)).val =
      (Z2.literal (algebraMap k (P k I)) F).dg.m (show (0:ℤ)+0=0 from rfl)
        (foldLiteralClosed31 hB hC g).val (foldLiteralClosed31 hA hB f).val := by
  change framedPowerSeriesRow31 (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 C hC)
      (foldParityRangeMap31 (f ≫ g) 0) (foldParityRangeMap31 (f ≫ g) 1) = _
  rw [foldParityRangeMap_comp31,foldParityRangeMap_comp31]
  exact framedPowerSeriesRow_comp31
    (Q:=foldTotalFiniteMF31 A hA) (T:=foldTotalFiniteMF31 B hB) (V:=foldTotalFiniteMF31 C hC)
    (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
    (foldParityRangeMap31 g 0) (foldParityRangeMap31 g 1)

#print axioms foldParityRangeMap_comp31
#print axioms foldLiteralLabel31
#print axioms foldLiteralClosed31
#print axioms foldLiteralClosed_id31
#print axioms foldLiteralClosed_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
