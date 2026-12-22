import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsThroughFiveIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1ThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticCorrectedDefectFilSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferLeadingCompositionChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuinticDeconcQuadratic31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectDelta31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusDefectEmptyUnary31

/-! The new actual sextic update does not spoil the checked shorter
rows. This is comparison of native defects on the same word, followed
by preservation of the existing Fil 6 only. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "m₊₊" => (originalShortBasisOpsThroughSix31 A)
local notation "F₊₊" => (originalShortBasisWordMapThroughSix31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "E₊₊" => (originalPlusTransferDefect31 X g m₊₊ F₊₊)

theorem originalShortBasisSextic_defectBeforeSix31 (w : List (Sigma (J I))) (h : w.length < 6) :
    E₊₊ (word w) = E₊ (word w) := by
  have nil : F₊ (word ([] : List (Sigma (J I)))) = 0 :=
    originalShortBasisWordMapThroughFive_empty31 A
  have nil' : F₊₊ (word ([] : List (Sigma (J I)))) = 0 :=
    (originalShortBasisWordMapThroughSix_off31 A [] (by simp)).trans nil
  by_cases hn : w = []
  · subst w
    exact (originalPlusTransfer_emptyDefect31 X g m₊₊ F₊₊ nil').trans
      (originalPlusTransfer_emptyDefect31 X g m₊ F₊ nil).symm
  · have hb (u : List (Sigma (J I))) (hu : u.length < w.length) : m₊₊ u = m₊ u :=
      originalShortBasisOpsThroughSix_off31 A u (by omega)
    have hf (u : List (Sigma (J I))) (hu : u.length < w.length) :
        F₊₊ (word u) = F₊ (word u) :=
      originalShortBasisWordMapThroughSix_off31 A u (by omega)
    have unary (c : Sigma (J I)) : m₊₊ [c] = 0 :=
      (originalShortBasisOpsThroughSix_off31 A [c] (by simp)).trans
        (originalShortBasisOpsThroughFive_unaryZero31 A c)
    have shortF : Fil w.length (F₊₊ - F₊) := by
      intro u hu
      change F₊₊ (word u) - F₊ (word u) = 0
      exact sub_eq_zero.mpr (hf u hu)
    have q : DGSide.quadratic g F₊₊ (word w) = DGSide.quadratic g F₊ (word w) :=
      originalPlusTransfer_firstLength_quadraticSame31 g F₊₊ F₊ w nil' nil hf
    have mw : m₊₊ w = m₊ w := originalShortBasisOpsThroughSix_off31 A w (by omega)
    have fw : F₊₊ (word w) = F₊ (word w) :=
      originalShortBasisWordMapThroughSix_off31 A w (by omega)
    have hc : F₊₊ (insertionBar g m₊₊ (word w)) - F₊ (insertionBar g m₊ (word w)) = 0 := by
      calc
        _ = F₊ (BarTriangular.letter (m₊₊ w - m₊ w)) :=
          originalPlusTransfer_firstLength_compositionChange31 g m₊₊ m₊ F₊₊ F₊ hn hb unary shortF
        _ = 0 := by simp only [mw, sub_self, map_zero]
    calc
      _ = (X).d (F₊₊ (word w) - F₊ (word w)) + E₊ (word w) -
            (F₊₊ (insertionBar g m₊₊ (word w)) - F₊ (insertionBar g m₊ (word w))) :=
        originalPlusTransfer_defectDelta_ofQuadraticSame31 X g m₊₊ m₊ F₊₊ F₊ w q
      _ = _ := by simp only [fw, sub_self, map_zero, zero_add, hc, sub_zero]

theorem originalShortBasisThroughSix_defectFilSix31 : Fil 6 E₊₊ := by
  intro w h
  exact (originalShortBasisSextic_defectBeforeSix31 A w h).trans
    (originalShortBasisQuintic_correctedDefect_filSix31 A w h)

#print axioms originalShortBasisSextic_defectBeforeSix31
#print axioms originalShortBasisThroughSix_defectFilSix31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
