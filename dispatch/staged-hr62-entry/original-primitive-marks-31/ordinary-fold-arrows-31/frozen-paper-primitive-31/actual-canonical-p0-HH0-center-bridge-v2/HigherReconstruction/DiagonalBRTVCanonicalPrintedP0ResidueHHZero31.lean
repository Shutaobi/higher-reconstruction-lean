import HigherReconstruction.DiagonalWalkFullMapActionAt31
import HigherReconstruction.DiagonalBRTVCenterReadAtZeroRetract31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0SupportedSplit31
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! The original p₀ in the very same supported SY model reads the
actual residue graph's HH⁰ evaluation, sandwiched by the already
checked original α∘i and its retraction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
open PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I J} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0) (P : Hoch.Panels.{u,u,u+1} k)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
private abbrev printedHHSupportedTable31 := (Srefc).supported.dg
local notation "L" => printedHHSupportedTable31 (k:=k) (R:=R)
local notation "κs" => Singularity.supportedResidueLabel31 (Srefc)
local notation "P₀s" => canonicalPrintedP0SupportedLabel31 e nz

abbrev canonicalPrintedResidueHHZeroModel31 :=
  P.small.atCat (Hoch.solo ((L).atLabel (κs)))

abbrev canonicalPrintedSupportedHHZeroModel31 :=
  P.large.atCat (Srefc).supported

abbrev canonicalPrintedResidueGraphFullMap31 :=
  Singularity.originalResidueLiteralPull31 (Srefc) P

def canonicalPrintedResidueGraphEval31
    (x : (canonicalPrintedSupportedHHZeroModel31 (R:=R) P).groups.X (-1)) :
    (L).Hom (κs) (κs) 0 :=
  (Singularity.originalResidueFullSingleton31 (Srefc)).mapH () ()
    (((canonicalPrintedResidueHHZeroModel31 (R:=R) P).reading.act
      ((canonicalPrintedResidueGraphFullMap31 (R:=R) P).run.run (-1) x)).val ())

omit [CharZero k] in
theorem canonicalPrintedResidueGraphEval_eq31
    (x : (canonicalPrintedSupportedHHZeroModel31 (R:=R) P).groups.X (-1)) :
    canonicalPrintedResidueGraphEval31 (R:=R) P x =
      (((canonicalPrintedSupportedHHZeroModel31 (R:=R) P).reading.act x).val (κs)) :=
  (canonicalPrintedResidueGraphFullMap31 (R:=R) P).action_at31 x ()

theorem canonicalPrintedP0HHZero_fromResidueGraph31
    (x : (canonicalPrintedSupportedHHZeroModel31 (R:=R) P).groups.X (-1)) :
    ((canonicalPrintedSupportedHHZeroModel31 (R:=R) P).reading.act x).val (P₀s) =
      (L).comp (zero_add (0 : ℤ)) (canonicalPrintedSupportedP0Ret31 e nz)
        ((L).comp (zero_add (0 : ℤ)) (canonicalPrintedResidueGraphEval31 (R:=R) P x)
          (canonicalPrintedSupportedP0Inc31 e nz)) := by
  rw [canonicalPrintedResidueGraphEval_eq31]
  exact Table.Center.value_of_zero_retract31
    ((canonicalPrintedSupportedHHZeroModel31 (R:=R) P).reading.act x)
    (canonicalPrintedSupportedP0Inc31 e nz) (canonicalPrintedSupportedP0Ret31 e nz)
    (canonicalPrintedSupportedP0_split31 e nz)

#print axioms canonicalPrintedResidueGraphEval_eq31
#print axioms canonicalPrintedP0HHZero_fromResidueGraph31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
