import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferLeadingCompositionChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31

/-! The exact five-letter update at the original cutoff. The caller
can supply the two corrected maps by their outside-arity-five reads.
The right side is the original unary action, not a fifth Taylor term. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
variable (a d e f y : Sigma (J I))
local notation "w" => ([a,d,e,f,y] : List (Sigma (J I)))

theorem originalShortBasisQuintic_insertionChange31
    (m' : List (Sigma (J I)) → Letters k (Sigma (J I)))
    (cut : ∀ v : List (Sigma (J I)), v.length ≠ 5 → m' v = m v) :
    insertionBar g m' (word w) - insertionBar g m (word w) =
      BarTriangular.letter (m' w - m w) := by
  refine originalPlusInsertion_firstLengthChange31 g m' m (by simp) ?_
  intro v hv
  change v.length < 5 at hv
  exact cut v (by omega)

theorem originalShortBasisQuintic_compositionChange31
    (m' : List (Sigma (J I)) → Letters k (Sigma (J I)))
    (F' : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (cut : ∀ v : List (Sigma (J I)), v.length ≠ 5 → m' v = m v)
    (fCut : ∀ v : List (Sigma (J I)), v.length ≠ 5 → F' (word v) = F (word v)) :
    F' (insertionBar g m' (word w)) - F (insertionBar g m (word w)) =
      F (BarTriangular.letter (m' w - m w)) := by
  have before (v : List (Sigma (J I))) (hv : v.length < List.length w) : m' v = m v := by
    change v.length < 5 at hv
    exact cut v (by omega)
  have unary' (z : Sigma (J I)) : m' [z] = 0 :=
    (cut [z] (by decide)).trans (show m [z] = 0 from rfl)
  have fBefore : Fil (List.length w) (F'-F) := by
    intro v hv
    change v.length < 5 at hv
    change F' (word v) - F (word v) = 0
    rw [fCut v (by omega),sub_self]
  exact originalPlusTransfer_firstLength_compositionChange31 g m' m F' F (by simp)
    before unary' fBefore

#print axioms originalShortBasisQuintic_insertionChange31
#print axioms originalShortBasisQuintic_compositionChange31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
