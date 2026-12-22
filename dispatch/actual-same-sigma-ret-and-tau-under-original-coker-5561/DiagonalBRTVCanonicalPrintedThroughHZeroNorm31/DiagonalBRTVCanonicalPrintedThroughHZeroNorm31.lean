import HigherReconstruction.DiagonalBRTVIdentityLegOriginalHZero31
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetCokerPacket31
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31

/-! Identify the H⁰ functor of the *written* through path with its
raw first leg and the same constructed τ. This is a functorial
identification, not a consequence of only knowing where two objects go. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable {S : Singularity k R} (U : Singularity.Comparison A e S) (nz : A.potential ≠ 0)

def throughHZeroCokerIsoOfForward31
    (τ : Route (ordinary A.normalized.potential).model S.model)
    (h : U.orlov.forward (Source.regular_fibre A nz) = τ.symm) :
    (U.through nz).originalHZeroEquiv31.functor ≅
      (((ordinary A.normalized.potential).raw (Source.splitClosed A)).originalHZeroEquiv31.functor ⋙
        τ.originalHZeroEquiv31.functor) := by
  unfold Singularity.Comparison.through
  rw [h]
  let F := ((ordinary A.normalized.potential).raw (Source.splitClosed A)).originalHZeroEquiv31.functor ⋙
    τ.originalHZeroEquiv31.functor
  exact Functor.isoWhiskerLeft F (Route.identityLeg_originalHZeroIso31 S.model) ≪≫
    Functor.rightUnitor F

#print axioms throughHZeroCokerIsoOfForward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
variable (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
    (F:=A.normalized.potential) (Source.presentation A e))
local notation "a₀" => Source.regular_fibre A nz
private abbrev printedChartTauHZeroFunctor31 :=
  (p.cokerRoute31 (a₀)).originalHZeroEquiv31.functor
local notation "Hτ" => printedChartTauHZeroFunctor31 e nz p
local notation "ητ" => p.cokerEta31 (a₀)

def canonicalPrintedThroughHZeroIso31 :
    ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz).originalHZeroEquiv31.functor ≅
      (((ordinary A.normalized.potential).raw (Source.splitClosed A)).originalHZeroEquiv31.functor ⋙
        (Hτ)) :=
  (actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).throughHZeroCokerIsoOfForward31
    nz (p.cokerRoute31 (a₀)) (p.orlov_forward_cokerRoute31 (a₀) (a₀))

#print axioms canonicalPrintedThroughHZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
