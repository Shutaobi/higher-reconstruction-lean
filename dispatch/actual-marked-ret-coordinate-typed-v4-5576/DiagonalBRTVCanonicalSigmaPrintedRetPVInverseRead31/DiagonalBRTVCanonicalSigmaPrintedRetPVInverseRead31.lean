import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedRetCoordinates31

/-! The original inverse is still the very same folded PV inverse
followed by the inverse Fold coordinate; all maps are typed first. -/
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




theorem canonicalPrintedResidueToP0_coordinate31 :
    (show (canonicalSigmaPrintedRetResidueObj31 (k:=k) (R:=R)) ⟶
      canonicalSigmaPrintedRetPartObj31 e from canonicalPrintedResidueToP031 e nz) =
      ((canonicalSigmaPrintedRetPVInv31 e nz) ≫
        (canonicalSigmaPrintedWholeCokerImageIso31 e nz).inv) ≫
        canonicalSigmaPrintedCoherentRetImage31 e :=
  rfl

#print axioms canonicalPrintedResidueToP0_coordinate31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
