import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31

/-! A degree -1 boundary for the actual printed p₀ split in the
canonical SY table. The forward representative is the strict Θ of
the literal ordinary α∘i, and the reverse represents the fixed iso
and printed p. No arbitrary old-S model or ordinary–MF map appears. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
open DiagonalClasses (pick cls_pick cls_eq)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1250000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

private abbrev printedP0ActualCoherentObj31 (e : R ≃ₐ[k] Hyp A.potential) :=
  object (rawFrozenPrintedPartCoh31 e)
local notation "Lₒ" => (actualSYTable31 k (R:=R))
local notation "Pₒ" => (printedP0ActualCoherentObj31 e)
local notation "Kₒ" => (object (Coh.residue R))

def canonicalPrintedP0ForwardCycle31 : (Lₒ).ZMap Pₒ Kₒ 0 :=
  actualSYCoherentCycle31 k (A:=rawFrozenPrintedPartCoh31 e) (B:=Coh.residue R)
    (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
      (frozenPrintedP0IncR31 e))

def canonicalPrintedP0BackCycle31 (nz : A.potential ≠ 0) : (Lₒ).ZMap Kₒ Pₒ 0 :=
  pick ((Lₒ).hom Kₒ Pₒ) 0 (canonicalPrintedResidueToP031 e nz)

def canonicalPrintedP0IdentityCycle31 : (Lₒ).ZMap Pₒ Pₒ 0 :=
  actualSYCoherentCycle31 k (A:=rawFrozenPrintedPartCoh31 e) (B:=rawFrozenPrintedPartCoh31 e)
    LinearMap.id

theorem canonicalPrintedP0ForwardCycle31_cls (nz : A.potential ≠ 0) :
    Table.degreeZero (canonicalPrintedP0ForwardCycle31 e) =
      canonicalPrintedP0IntoResidue31 e nz :=
  (canonicalPrintedP0IntoResidue_read31 e nz).symm

theorem canonicalPrintedP0BackCycle31_cls (nz : A.potential ≠ 0) :
    Table.degreeZero (canonicalPrintedP0BackCycle31 e nz) =
      canonicalPrintedResidueToP031 e nz :=
  cls_pick (canonicalPrintedResidueToP031 e nz)

omit [IsLocalRing R] in
theorem canonicalPrintedP0IdentityCycle31_cls :
    Table.degreeZero (canonicalPrintedP0IdentityCycle31 e) = (Lₒ).ident Pₒ :=
  (actualSYReferenceSingularity31 k (R:=R)).coh.one (rawFrozenPrintedPartCoh31 e)

theorem canonicalPrintedP0RetractionBoundary31 (nz : A.potential ≠ 0) :
    ∃ u : ((Lₒ).hom Pₒ Pₒ).X (-1),
      (((Lₒ).hom Pₒ Pₒ).d (-1)) u =
        ((Lₒ).zcomp (zero_add (0:ℤ)) (canonicalPrintedP0BackCycle31 e nz)
          (canonicalPrintedP0ForwardCycle31 e)).val - (canonicalPrintedP0IdentityCycle31 e).val := by
  let f := canonicalPrintedP0ForwardCycle31 e
  let g := canonicalPrintedP0BackCycle31 e nz
  let i := canonicalPrintedP0IdentityCycle31 e
  let c := (Lₒ).zcomp (zero_add (0:ℤ)) g f
  have hc : Table.degreeZero c = Table.degreeZero i := by
    calc
      _ = (Lₒ).comp (zero_add (0:ℤ)) (Table.degreeZero g) (Table.degreeZero f) :=
        ((Lₒ).comp_cls (zero_add (0:ℤ)) g f).symm
      _ = canonicalPrintedP0IntoResidue31 e nz ≫ canonicalPrintedResidueToP031 e nz :=
        congrArg₂ (fun y x => (Lₒ).comp (zero_add (0:ℤ)) y x)
          (canonicalPrintedP0BackCycle31_cls e nz) (canonicalPrintedP0ForwardCycle31_cls e nz)
      _ = (Lₒ).ident Pₒ := canonicalPrintedP0_retractionOnResidue31 e nz
      _ = _ := (canonicalPrintedP0IdentityCycle31_cls e).symm
  exact ((cls_eq c i).trans
    (DiagonalEnriched.boundary_at (D:=(Lₒ).hom Pₒ Pₒ) (n:=(-1:ℤ)) (c.val-i.val))).mp hc

#print axioms canonicalPrintedP0ForwardCycle31_cls
#print axioms canonicalPrintedP0BackCycle31_cls
#print axioms canonicalPrintedP0IdentityCycle31_cls
#print axioms canonicalPrintedP0RetractionBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
