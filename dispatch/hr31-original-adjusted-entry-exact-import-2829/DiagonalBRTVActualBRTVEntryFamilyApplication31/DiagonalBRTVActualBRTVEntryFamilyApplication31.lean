import HigherReconstruction.DiagonalBRTVOriginalPVFromNativeBoundedRealization31
import HigherReconstruction.DiagonalSelectedTwLiteralEntry
import HigherReconstruction.DiagonalSelectedTwOriginal

/-! Exact named-theorem application at all presentations of a fixed R and S.
The BRTV/EP Orlov-and-entry conclusion is requested only on the specified
literal fibre after its geometric applicability is discharged.  PV on the
same S comes from the proved native cone calculation and one actual
marked bounded realization, uniformly for the two charts and all b. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open FormalDiagonalHessian BRTV
variable {h R : Type} [Field h] [CommRing R] [Algebra h R] [IsLocalRing R]
set_option maxRecDepth 4700

/-- The published BRTV 2.49 / EP 2.7 comparison and objectwise literal
entry readback, with both models at the very same specified fibre.
This does not identify the morphism-level normalization of a *different*
already chosen Orlov route. -/
def PublishedOrlovEntryFamily31 (S : Singularity h R) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (q : P h I),
    Affine q → q ∈ IsLocalRing.maximalIdeal (P h I)^2 →
      ∀ (e : R ≃ₐ[h] Hyp q), ∃ O : Orlov (Fibre.ofEquiv e) S (ordinary q), O.Entry

theorem BRTVon_of_published_entry_and_bounded_realization31 (S : Singularity h R)
    (J : OriginalNativeBoundedRealization31 S) (O : PublishedOrlovEntryFamily31 S) :
    BRTVon S := by
  intro I _ _ q nz hq e
  obtain ⟨o, hc⟩ := O q (affine nz) hq e
  exact ⟨⟨o, hc, originalKoszul_of_bounded_quotientRealization31 (Fibre.ofEquiv e) S J⟩⟩

#print axioms BRTVon_of_published_entry_and_bounded_realization31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar FormalDiagonalHessian BRTV
open Periodic
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] [CharZero k] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k)
set_option maxRecDepth 4700

theorem adjustedPV_exact_chart_application31 (J : OriginalNativeBoundedRealization31 p.singular) :
    let A := E.split m
    Affine A.normalized.potential ∧
       A.normalized.potential ≠ 0 ∧
       A.normalized.potential ∈ IsLocalRing.maximalIdeal (P k I)^2 ∧
       Koszul (Source.presentation A (E.chart m)) p.singular :=
  ⟨Source.regular_fibre (E.split m) (E.split_nz m),
    (E.split m).preserves_nonzero (E.split_nz m), (E.split m).normalized.chart.h,
    originalKoszul_of_bounded_quotientRealization31
      (Source.presentation (E.split m) (E.chart m)) p.singular J⟩

def actualOriginalFullSource_of_bounded_realization31 (J : OriginalNativeBoundedRealization31 p.singular) :
    Singularity.FullSource (Fibre.ofEquiv E.coords) p.singular :=
  p.full_source (originalKoszul_of_bounded_quotientRealization31 (Fibre.ofEquiv E.coords) p.singular J)

#print axioms adjustedPV_exact_chart_application31
#print axioms actualOriginalFullSource_of_bounded_realization31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
