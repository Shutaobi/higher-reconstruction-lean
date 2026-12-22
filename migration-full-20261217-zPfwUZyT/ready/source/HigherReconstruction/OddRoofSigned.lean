import HigherReconstruction.OddRoofTransferMu
import HigherReconstruction.OddRoofGeneral
/-! §3.1, odd case: the conditional theorem starts before scalar/unary
normalization and lands at the literally transported even graph point.
No independently chosen even model or path is needed. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LinearRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]

variable (P : Palette k I) (R : Palette k J)
  (N : Graph.Network P) (Y : Graph.Network R)
  {F : List (E P) → Letters k (E R)} {M : ℤ}
  (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
  (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

include strict in
theorem transported_component (dr : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    Joined P .even M (evenPoint P N)
      (Unary.Taylor.transfer (down a.odd.toStrict P R) (evenPoint R Y)) := by
  obtain ⟨hg,he⟩ := adjustment P R N Y a strict
  have j := marked_general P N dr hg large s he
    (transfer_uncurved a.odd.toStrict P R Y) (transfer_fixed a.odd.toStrict P R Y)
  rw [transfer_even_point,← transfer_literal]
  exact j

include strict in
theorem signed_comparison (dr : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    let L := a.odd.toStrict
    let B := downstairs L
    let target := Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame B) (evenPoint R Y)
    evenGL B = oddGL L ∧ evenScalar B = (lambda L)^2 ∧
      L.e.symm (Q k J) = ((lambda L)⁻¹).val • Q k I ∧
      B.e.symm (Unary.U k J) = ((lambda L)⁻¹).val^2 • Unary.U k I ∧
      (∀ v, B.e.symm (sectionOne v) = sectionOne ((oddGL L).symm v)) ∧
      restrict P (Unary.Taylor.transfer (up L P R) (oddPoint R Y)) = target ∧
      Joined P .even M (evenPoint P N) target := by
  let L := a.odd.toStrict
  refine ⟨same_GL L,squared_period L,(odd_formula L).2.2.2.1,?_,?_,
    transfer_points L P R Y,transported_component P R N Y a strict dr large s⟩
  · rw [(even_formula (downstairs L)).2.2.2,squared_period,← inv_pow]
    simp [L,pow_two]
  · intro v
    rw [(even_formula (downstairs L)).2.1,same_GL]

#print axioms transported_component
#print axioms signed_comparison
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
