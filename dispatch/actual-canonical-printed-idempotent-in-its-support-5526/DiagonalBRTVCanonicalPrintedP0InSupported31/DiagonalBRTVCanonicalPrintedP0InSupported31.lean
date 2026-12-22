import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31

/-! The original printed p₀-coker stalk, not a chosen substitute,
belongs to the exact closed-point support of the actual SY quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

abbrev canonicalPrintedP0AmbientLabel31 : (Srefc).model.Obj :=
  (Srefc).coh.atModule (rawFrozenPrintedPartCoh31 e)

theorem canonicalPrintedP0_inSupported31 (nz : A.potential ≠ 0) :
    (Srefc).model.dg.Hull (Srefc).residue (canonicalPrintedP0AmbientLabel31 e) := by
  let L := (Srefc).model.dg
  let X : (Srefc).model.Obj := canonicalPrintedP0AmbientLabel31 e
  let K : (Srefc).model.Obj := (Srefc).residue
  let i : L.Hom X K 0 := canonicalPrintedP0IntoResidue31 e nz
  let p : L.Hom K X 0 := canonicalPrintedResidueToP031 e nz
  have hp : L.comp (zero_add (0 : ℤ)) p i = L.ident X :=
    canonicalPrintedP0_retractionOnResidue31 e nz
  exact .summand (n:=0) ⟨i,p,hp⟩ .base

def canonicalPrintedP0SupportedLabel31 (nz : A.potential ≠ 0) :
    (Srefc).supported.Obj :=
  ⟨canonicalPrintedP0AmbientLabel31 e, canonicalPrintedP0_inSupported31 e nz⟩

#print axioms canonicalPrintedP0AmbientLabel31
#print axioms canonicalPrintedP0_inSupported31
#print axioms canonicalPrintedP0SupportedLabel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
