import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0ResidueHHZero31
import HigherReconstruction.DiagonalBRTVResidueGraphRightClass31

/-! Use one actual graph cocycle for both restrictions. This pins
the HH⁰ computation to the original two graph legs, not just to an
existential equality of abstract ordinary centers. -/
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

theorem canonicalPrintedP0HHZero_sameResidueGraph31
    (x : (canonicalPrintedSupportedHHZeroModel31 (R:=R) P).groups.X (-1)) :
    ∃ c : Walk.Cycle (Singularity.originalResidueGraph31 (Srefc)) 0,
      (canonicalPrintedSupportedHHZeroModel31 (R:=R) P).cls
        (Singularity.originalResidueGraphRightCycle31 (Srefc) c) = x ∧
      (canonicalPrintedResidueHHZeroModel31 (R:=R) P).cls
        (Singularity.originalResidueGraphLeftCycle31 (Srefc) c) =
        (canonicalPrintedResidueGraphFullMap31 (R:=R) P).run.run (-1) x ∧
      ((canonicalPrintedSupportedHHZeroModel31 (R:=R) P).reading.act x).val (P₀s) =
        (L).comp (zero_add (0 : ℤ)) (canonicalPrintedSupportedP0Ret31 e nz)
          ((L).comp (zero_add (0 : ℤ))
            ((Singularity.originalResidueFullSingleton31 (Srefc)).mapH () ()
              (((canonicalPrintedResidueHHZeroModel31 (R:=R) P).reading.act
                ((canonicalPrintedResidueHHZeroModel31 (R:=R) P).cls
                  (Singularity.originalResidueGraphLeftCycle31 (Srefc) c))).val ()))
            (canonicalPrintedSupportedP0Inc31 e nz)) := by
  obtain ⟨c,hc,hl⟩ := Singularity.originalResidueLiteralPull_for_any_class31 (Srefc) P x
  refine ⟨c,hc,hl,?_⟩
  rw [hl]
  exact canonicalPrintedP0HHZero_fromResidueGraph31 e nz P x

#print axioms canonicalPrintedP0HHZero_sameResidueGraph31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
