import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedRetCoordinates31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedNaturality31

/-! Same Fold/entry coordinate naturality as 3240, using the
already typed degree-zero literal ret class rather than a functor
map whose source and target are being inferred in this equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
local notation "Σ₀" => canonicalSigmaPrintedFunctor31 e nz
local notation "u₀" => canonicalSigmaPrintedPartImageIso31 e nz
local notation "v₀" => canonicalSigmaPrintedPointImageIso31 e nz




omit [IsLocalRing R] in
theorem canonicalSigmaPrintedRetCoordinateSquare31 :
    canonicalSigmaPrintedCoherentRetImage31 e ≫ (u₀).inv =
      (canonicalSigmaPrintedWholeCokerImageIso31 e nz).hom ≫
        canonicalSigmaPrintedRet31 e nz :=
  canonicalSigmaPrintedRet_natural31 e nz

#print axioms canonicalSigmaPrintedRetCoordinateSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
