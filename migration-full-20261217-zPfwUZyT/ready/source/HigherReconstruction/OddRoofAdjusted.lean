import HigherReconstruction.OddRoofMarkedGauge
import HigherReconstruction.HHBarCharHExtUnaryBar
/-! Normalization of the actual *unadjusted* comparison.
Strict unitality is required of the original Taylor terms; it does not follow
from being graded and bijective. Linear covariance at the target remains
an explicit identity of operations, not an assumed Maurer–Cartan path. -/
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
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
open Gauge
open Finset
variable [CharZero k] {X U : Arrays P}

variable {J : Type*} [Fintype J] [DecidableEq J] (R : Palette k J)
  (N : Graph.Network P) (Y : Graph.Network R)
  {F : List (E P) → Letters k (E R)}
  (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
  (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

include strict in
theorem adjustment :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let V := Unary.Taylor.transfer (Unary.Taylor.linear P.oddFrame R.oddFrame L) (operations R Y true)
    GaugeData P G ∧ Intertwines P G (operations P N true) V := by
  obtain ⟨_,_,_,_,_,_,i,_,_,v,_⟩ := a.odd_bar
  exact ⟨⟨i.graded,Unary.Taylor.adjusted_unit P.oddFrame R.oddFrame F _ strict,v⟩,i.chain⟩

include strict in
theorem even_after_adjustment (dr : DRComponentInput k I) (T : Graph.Network P)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    (cov : Unary.Taylor.transfer (Unary.Taylor.linear P.oddFrame R.oddFrame a.odd.toStrict)
      (operations R Y true) = operations P T true) :
    Joined P .even M (evenPoint P N) (evenPoint P T) := by
  obtain ⟨hg,he⟩ := adjustment P R N Y a strict
  rw [cov] at he
  exact even_via_gauge P N T dr hg large s he

#print axioms adjustment
#print axioms even_after_adjustment
end Prism
end Taylor
end HigherReconstruction.OddRoof
