import HigherReconstruction.OddRoofGL
import HigherReconstruction.OddRoofScaledHKR
/-! End-to-end specialization to the two literal linear changes. Finite
GL covariance here is an identity with conjugation of the rescaled finite
Taylor array; analytic naturality is not built into Graph.Network. -/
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
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]

open LinearRoof
variable (P : Palette k I) (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
    {F : List (E P) → Letters k (E R)} {M : ℤ}

def finitePoint (L : Unary.Strict (evenWeights k I) (evenWeights k J)) :=
  lift false P.g P.g 1 (transformed L P R Y) - mu₀ P

theorem direct_component
    (a : Unary.Taylor.Input P.evenFrame R.evenFrame F (operations P N false) (operations R Y false))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    Joined P .even M (evenPoint P N) (finitePoint P R Y a.even.toStrict) := by
  have h := even_component P R N Y a strict large s
  rw [graph_covariance] at h
  exact h

theorem signed_component
    (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (dr : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    Joined P .even M (evenPoint P N) (finitePoint P R Y (downstairs a.odd.toStrict)) := by
  have h := transported_component P R N Y a strict dr large s
  unfold down at h
  rw [graph_covariance] at h
  exact h

theorem signed_weights (L : Unary.Strict (oddWeights k I) (oddWeights k J)) :
    transformed (downstairs L) P R Y =
      Unary.Taylor.transfer (finiteLinear (downstairs L) P R)
        (changed ((lambda L)⁻¹^2) Y).m := by
  rw [transformed,squared_period,inv_pow]

theorem signed_axes (L : Unary.Strict (oddWeights k I) (oddWeights k J)) (i : I) :
    finiteLinear (downstairs L) P R (P.axis i) =
      ∑ j : J, (oddGL L (Pi.single i 1)) j • R.axis j := by
  rw [gl_axis,same_GL]

#print axioms direct_component
#print axioms signed_component
#print axioms signed_weights
#print axioms signed_axes
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
