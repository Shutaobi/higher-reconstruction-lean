import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSliceCap31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicReducedDual31
import HigherReconstruction.DiagonalBRTVNativeCovectorProductExact31

/-! The alternating literal Nat free-slice differential is dual
exact on an explicitly coordinated target, by the two physical
same-Q parity proofs. No different source terms are chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
variable {W J : Type u} [AddCommGroup W] [Module R W]

abbrev actualLiteralPeriodicSourceStep31 (e : Bool) :
    (actualLiteralPeriodicSourceMiddle31 s Q (Bool.not e)).M →ₗ[R]
      (actualLiteralPeriodicSourceMiddle31 s Q e).M :=
  (actualLiteralPeriodicSourceIncl31 s Q e).comp (actualLiteralPeriodicSourceProj31 s Q (Bool.not e))

theorem actualLiteralPeriodicSourceStep_dual31 (hF : F ≠ 0) (e : Bool) (coord : W ≃ₗ[R] (J → R))
    (φ : (actualLiteralPeriodicSourceMiddle31 s Q (Bool.not e)).M →ₗ[R] W)
    (hφ : ∀ x, φ (actualLiteralPeriodicSourceStep31 s Q (Bool.not e) x) = 0) :
    ∃ ψ : (actualLiteralPeriodicSourceMiddle31 s Q e).M →ₗ[R] W,
      ∀ x, ψ (actualLiteralPeriodicSourceStep31 s Q e x) = φ x := by
  cases e with
  | false =>
      exact actualNativeCovectorProductExact31 (actualLiteralPeriodicReducedDZero31 s Q)
        (actualLiteralPeriodicReducedDOne31 s Q) coord (actualLiteralPeriodicOddDualExact31 s Q hF) φ hφ
  | true =>
      exact actualNativeCovectorProductExact31 (actualLiteralPeriodicReducedDOne31 s Q)
        (actualLiteralPeriodicReducedDZero31 s Q) coord (actualLiteralPeriodicEvenDualExact31 s Q hF) φ hφ

theorem actualLiteralFreeSliceDiff_dual31 (hF : F ≠ 0) (initial : Bool) (j : ℕ)
    (coord : W ≃ₗ[R] (J → R))
    (φ : (actualLiteralFreeSliceAt31 s Q initial (j+1)).M →ₗ[R] W)
    (hφ : ∀ x, φ (actualLiteralFreeSliceDiff31 s Q initial (j+1) x) = 0) :
    ∃ ψ : (actualLiteralFreeSliceAt31 s Q initial j).M →ₗ[R] W,
      ∀ x, ψ (actualLiteralFreeSliceDiff31 s Q initial j x) = φ x :=
  actualLiteralPeriodicSourceStep_dual31 s Q hF (actualLiteralConnectingParityAt31 initial j) coord φ hφ

#print axioms actualLiteralPeriodicSourceStep_dual31
#print axioms actualLiteralFreeSliceDiff_dual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
