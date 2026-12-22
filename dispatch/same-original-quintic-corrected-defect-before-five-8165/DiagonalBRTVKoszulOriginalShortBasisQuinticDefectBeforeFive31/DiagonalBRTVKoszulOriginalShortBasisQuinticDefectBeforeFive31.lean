import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferLeadingCompositionChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuinticDeconcQuadratic31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectDelta31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusDefectEmptyUnary31

/-! The actual quintic correction leaves the original native defect
unchanged on shorter words. This compares the two chosen word operators;
it needs no closedness of the old quintic obstruction and no Fil 5 E. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "g" => (susp (J I))

theorem originalShortBasisQuintic_defectBeforeFive31 (w : List (Sigma (J I)))
    (short : w.length < 5) :
    originalPlusTransferDefect31 X g m₊ F₊ (word w) =
      originalPlusTransferDefect31 X g m F (word w) := by
  have h₀ : F (word ([] : List (Sigma (J I)))) = 0 :=
    originalShortBasisWordMap_read31 A []
  have h₀' : F₊ (word ([] : List (Sigma (J I)))) = 0 :=
    (originalShortBasisWordMapThroughFive_off31 A [] (by decide)).trans h₀
  by_cases hn : w = []
  · subst w
    exact (originalPlusTransfer_emptyDefect31 X g m₊ F₊ h₀').trans
      (originalPlusTransfer_emptyDefect31 X g m F h₀).symm
  · have hb (u : List (Sigma (J I))) (hu : u.length < w.length) : m₊ u = m u :=
      originalShortBasisOpsThroughFive_off31 A u (by omega)
    have hf (u : List (Sigma (J I))) (hu : u.length < w.length) :
        F₊ (word u) = F (word u) :=
      originalShortBasisWordMapThroughFive_off31 A u (by omega)
    have hu (a : Sigma (J I)) : m₊ [a] = 0 :=
      (originalShortBasisOpsThroughFive_off31 A [a] (by decide)).trans
        (show m [a] = 0 from rfl)
    have shortF : Fil w.length (F₊ - F) := by
      intro u hu'
      change F₊ (word u) - F (word u) = 0
      exact sub_eq_zero.mpr (hf u hu')
    have q : DGSide.quadratic g F₊ (word w) = DGSide.quadratic g F (word w) :=
      originalPlusTransfer_firstLength_quadraticSame31 g F₊ F w h₀' h₀ hf
    have mw : m₊ w = m w := originalShortBasisOpsThroughFive_off31 A w (by omega)
    have fw : F₊ (word w) = F (word w) :=
      originalShortBasisWordMapThroughFive_off31 A w (by omega)
    have hc : F₊ (insertionBar g m₊ (word w)) - F (insertionBar g m (word w)) = 0 := by
      calc
        _ = F (BarTriangular.letter (m₊ w - m w)) :=
          originalPlusTransfer_firstLength_compositionChange31 g m₊ m F₊ F hn hb hu shortF
        _ = 0 := by simp only [mw, sub_self, map_zero]
    calc
      _ = (X).d (F₊ (word w) - F (word w)) +
            originalPlusTransferDefect31 X g m F (word w) -
            (F₊ (insertionBar g m₊ (word w)) - F (insertionBar g m (word w))) :=
        originalPlusTransfer_defectDelta_ofQuadraticSame31 X g m₊ m F₊ F w q
      _ = _ := by simp only [fw, sub_self, map_zero, zero_add, hc, sub_zero]

#print axioms originalShortBasisQuintic_defectBeforeFive31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
