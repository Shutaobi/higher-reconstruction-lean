import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0InSupported31

/-! Read the unchanged original α∘i and p inside the actual *full*
supported table, including the original conjugated E₁₁ on κ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

variable (nz : A.potential ≠ 0)
local notation "P₀s" => canonicalPrintedP0SupportedLabel31 e nz
local notation "κs" => Singularity.supportedResidueLabel31 (Srefc)

def canonicalPrintedSupportedP0Inc31 : (Srefc).supported.dg.Hom (P₀s) (κs) 0 :=
  canonicalPrintedP0IntoResidue31 e nz

def canonicalPrintedSupportedP0Ret31 : (Srefc).supported.dg.Hom (κs) (P₀s) 0 :=
  canonicalPrintedResidueToP031 e nz

def canonicalPrintedSupportedResidueProjector31 : (Srefc).supported.dg.Hom (κs) (κs) 0 :=
  (canonicalPrintedWholeResidueIso31 e nz).inv ≫
    ((canonicalPrintedRefQ31 k R).map (printedProjOrdinaryArrow31 e) ≫
      (canonicalPrintedWholeResidueIso31 e nz).hom)

theorem canonicalPrintedSupportedP0_split31 :
    (Srefc).supported.dg.comp (zero_add (0 : ℤ))
      (canonicalPrintedSupportedP0Ret31 e nz) (canonicalPrintedSupportedP0Inc31 e nz) =
      (Srefc).supported.dg.ident (P₀s) :=
  canonicalPrintedP0_retractionOnResidue31 e nz

theorem canonicalPrintedSupportedP0_projector31 :
    (Srefc).supported.dg.comp (zero_add (0 : ℤ))
      (canonicalPrintedSupportedP0Inc31 e nz) (canonicalPrintedSupportedP0Ret31 e nz) =
      canonicalPrintedSupportedResidueProjector31 e nz :=
  canonicalPrintedResidueProjector_read31 e nz

#print axioms canonicalPrintedSupportedP0Inc31
#print axioms canonicalPrintedSupportedP0Ret31
#print axioms canonicalPrintedSupportedResidueProjector31
#print axioms canonicalPrintedSupportedP0_split31
#print axioms canonicalPrintedSupportedP0_projector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
