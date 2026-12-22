import HigherReconstruction.DiagonalSection31ActualMarkedOddComponent31
import HigherReconstruction.OddRoofSigned

/-! The same strictified original unary arrow, with the same period
scaling, supplies the odd interval before projection to E₀. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable (P : Palette k I) (R : Palette k J)
  (N : Graph.Network P) (Y : Graph.Network R)
  {F : List (E P) → Letters k (E R)} {M : ℤ}
  (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
  (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

include strict in
theorem actualAdjustedOddJoined31
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    Joined P .odd M (oddPoint P N)
      (Unary.Taylor.transfer (up a.odd.toStrict P R) (oddPoint R Y)) := by
  obtain ⟨hg,he⟩ := adjustment P R N Y a strict
  have j := actualMarkedGeneralOdd31 P N hg large s he
    (transfer_uncurved a.odd.toStrict P R Y) (transfer_fixed a.odd.toStrict P R Y)
  rw [d,dg₁_m] at j
  rw [transfer_odd_point]
  exact j

#print axioms actualAdjustedOddJoined31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
