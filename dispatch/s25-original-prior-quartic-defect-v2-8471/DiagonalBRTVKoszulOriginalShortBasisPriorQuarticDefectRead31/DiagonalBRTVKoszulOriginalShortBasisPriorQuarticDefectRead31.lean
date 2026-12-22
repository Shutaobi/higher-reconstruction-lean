import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisThroughThreeCut31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1FixedGradeRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuinticDeconcQuadratic31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferLeadingCompositionChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectDelta31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectQuartic31
import HigherReconstruction.KGDiff

/-! The defect before the original four-input correction is the native
put of its exact printed quartic row. The original corrected relation
and the original contraction balance cancel the same differential. -/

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
local notation "m₋" => (originalShortBasisOpsThroughThree31 A)
local notation "m₊" => (originalShortBasisOpsThroughFour31 A)
local notation "F₋" => (originalShortBasisWordMapThroughThree31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFour31 A)
local notation "E₋" => (originalPlusTransferDefect31 X g m₋ F₋)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)

theorem originalShortBasisPriorQuarticDefect_read31 (a d e f : Sigma (J I)) :
    E₋ (word [a, d, e, f]) =
      Assemble.put Z (originalShortQuarticBasisDegree31 a d e f + 1)
        (originalShortQuarticBasisTerms31 A a d e f).defect := by
  let w : List (Sigma (J I)) := [a, d, e, f]
  let n := originalShortQuarticBasisDegree31 a d e f
  let T := originalShortQuarticBasisTerms31 A a d e f
  let v : J I (n + 1) → k := originalShortM4BasisCoefficients31 A a d e f
  change E₋ (word w) = Assemble.put Z (n + 1) T.defect
  have hw : w.length = 4 := rfl
  have hne : w ≠ [] := by simp [w]
  have beforeM (q : List (Sigma (J I))) (hq : q.length < w.length) : m₊ q = m₋ q :=
    (originalShortBasisOpsThroughThree_before31 A q (by simpa only [hw] using hq)).symm
  have beforeF (q : List (Sigma (J I))) (hq : q.length < w.length) :
      F₊ (word q) = F₋ (word q) :=
    (originalShortBasisWordMapThroughThree_before31 A q (by simpa only [hw] using hq)).symm
  have hBefore : Fil w.length (F₊ - F₋) := by
    intro q hq
    change F₊ (word q) - F₋ (word q) = 0
    exact sub_eq_zero.mpr (beforeF q hq)
  have hNilAfter : F₊ (word []) = 0 := originalShortBasisWordMap_read31 A []
  have hNilBefore : F₋ (word []) = 0 :=
    (originalShortBasisWordMapThroughThree_before31 A [] (by simp)).trans hNilAfter
  have hQ : DGSide.quadratic g F₊ (word w) = DGSide.quadratic g F₋ (word w) :=
    originalPlusTransfer_firstLength_quadraticSame31 g F₊ F₋ w hNilAfter hNilBefore beforeF
  have hOpsBefore : m₋ w = 0 := originalShortBasisOpsThroughThree_after31 A w (by omega)
  have hOpsAfter : m₊ w = originalShortM4BasisRow31 A a d e f := rfl
  have hMapBefore : F₋ (word w) = 0 := originalShortBasisWordMapThroughThree_after31 A w (by omega)
  have hMapAfter : F₊ (word w) = Assemble.put Z n (originalShortF4BasisCochain31 A a d e f) :=
    originalShortBasisWordMap_read31 A w
  have h₁ (j : ℤ) (c : J I j) :
      F₋ (word [Sigma.mk j c]) = Assemble.put Z j (A.s j (Pi.single c 1)) :=
    (originalShortBasisWordMapThroughThree_before31 A [Sigma.mk j c] (by simp)).trans
      (originalShortBasisWordMap_read31 A [Sigma.mk j c])
  have hLeading :
      F₊ (insertionBar g m₊ (word w)) - F₋ (insertionBar g m₋ (word w)) =
        Assemble.put Z (n + 1) (A.s (n + 1) v) := by
    calc
      _ = F₋ (BarTriangular.letter (m₊ w - m₋ w)) :=
        originalPlusTransfer_firstLength_compositionChange31 (g := g) m₊ m₋ F₊ F₋
          hne beforeM (fun _ => rfl) hBefore
      _ = _ := by
        rw [hOpsBefore, sub_zero, hOpsAfter]
        exact originalKoszulNativeF1_coordinateLetters_read31 A F₋ h₁ (n + 1) v
  have hZero : E₊ (word w) = 0 := originalShortBasisDefect_quartic31 A a d e f
  have hDelta := originalPlusTransfer_defectDelta_ofQuadraticSame31 X g m₊ m₋ F₊ F₋ w hQ
  rw [hZero, hMapBefore, sub_zero, hMapAfter, hLeading] at hDelta
  have hPrior : (X).d (Assemble.put Z n (originalShortF4BasisCochain31 A a d e f)) +
      E₋ (word w) = Assemble.put Z (n + 1) (A.s (n + 1) v) :=
    sub_eq_zero.mp hDelta.symm
  have hBalance : (X).d (Assemble.put Z n (originalShortF4BasisCochain31 A a d e f)) +
      Assemble.put Z (n + 1) T.defect = Assemble.put Z (n + 1) (A.s (n + 1) v) := by
    change Assemble.d Z (Assemble.put Z n (originalShortF4BasisCochain31 A a d e f)) +
      Assemble.put Z (n + 1) T.defect = Assemble.put Z (n + 1) (A.s (n + 1) v)
    rw [Assemble.d_put, ← map_add]
    exact congrArg (fun x : (Z).c.X (n + 1) => Assemble.put Z (n + 1) x)
      (originalShortQuarticBasis_balance31 A a d e f).2.2
  exact add_left_cancel (hPrior.trans hBalance.symm)

theorem originalShortBasisPriorQuarticDefect_coord31 (a d e f : Sigma (J I)) :
    (show Assemble.Total Z from E₋ (word [a, d, e, f]))
        (originalShortQuarticBasisDegree31 a d e f + 1) =
      (originalShortQuarticBasisTerms31 A a d e f).defect := by
  have h := congrArg
    (fun x : Assemble.Total Z => x (originalShortQuarticBasisDegree31 a d e f + 1))
    (originalShortBasisPriorQuarticDefect_read31 A a d e f)
  simpa only [Assemble.put, DirectSum.lof_apply] using h

#print axioms originalShortBasisPriorQuarticDefect_read31
#print axioms originalShortBasisPriorQuarticDefect_coord31

end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
