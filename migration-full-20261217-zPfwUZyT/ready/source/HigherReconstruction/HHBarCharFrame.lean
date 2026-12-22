import HigherReconstruction.HHBarCharAlgebra
import HigherReconstruction.HHBarCharBiQuasi

/-!
The abstract two-sided construction is now instantiated, with no
basis/generation assumption, at the actual subalgebra of End(K).
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

open DiagonalBar (Frame Grade)
variable [CharZero k] (ad : Adapted T b)

def coordinates (k : Type*) [Field k] (T : Finset I) (n : ℤ) :
    space k T n →ₗ[k] L k T :=
  (Finsupp.lmapDomain k k (Sigma.mk n)).comp (basis k T n).repr.toLinearMap

omit [CharZero k] in
theorem decode_coordinates (x : space k T n) :
    decode k T (coordinates k T n x) = x.val := read_encode x

def frame : Frame (source ad) (algebra ad) where
  encode := coordinates k T
  grade x i hi := by
    rw [g,homogeneous x hi]
  onto {p} {a} ha := by
    have e : ∀ i ∈ a.support, i.1 = p := by
      intro i hi
      have h := ha i hi
      unfold g at h
      omega
    exact ⟨⟨_,decode_degree a e⟩,reencode (decode_degree a e)⟩
  injective p := by
    intro x y e
    apply Subtype.ext
    exact (decode_coordinates x).symm.trans ((congrArg (decode k T) e).trans (decode_coordinates y))
  d {p} x := by
    apply injective
    change decode k T (coordinates k T _ ((algebra ad).c.d p x)) =
      decode k T (deriv ad (coordinates k T p x))
    rw [decode_coordinates,decode_d,decode_coordinates]
    rfl
  mul {p q n} e x y := by
    apply injective
    change decode k T (coordinates k T n ((algebra ad).m e x y)) =
      decode k T (product k T (coordinates k T _ x) (coordinates k T _ y))
    rw [decode_coordinates,decode_mul,decode_coordinates,decode_coordinates]
    rfl

theorem frame_decode (x : (algebra ad).c.X n) :
    decode k T ((frame ad).encode n x) = x.val := read_encode x

theorem beta_quasi : Quasi (frame ad).beta := (frame ad).beta_quasi

#print axioms frame
#print axioms beta_quasi
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
