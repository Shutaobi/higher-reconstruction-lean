import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0InSupported31
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31

/-! The same actual Orlov Entry route, not simply an arbitrary
ambient split: it sends the original literal primitive to the
precisely constructed p₀-coker stalk. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

attribute [local irreducible] Source.presentation

namespace CanonicalPrintedP0

theorem through_carries31
    (U : Singularity.Comparison A e (Srefc)) (nz : A.potential ≠ 0) :
    (U.through nz).carries (frozenPrintedPrimitiveMF31 A)
      (canonicalPrintedP0AmbientLabel31 e) := by
  let N : (free A.normalized.potential).Obj := frozenPrintedPrimitiveMF31 A
  change (U.through nz).carries N ((Srefc).coh.atModule ((Source.presentation A e).cokernel N))
  refine ⟨_, (ordinary A.normalized.potential).raw_at (Source.splitClosed A) N,
    _, U.orlov.by_entry U.coker (Source.regular_fibre A nz) N, ?_⟩
  exact ⟨Table.Match.refl _ _⟩

end CanonicalPrintedP0

theorem canonicalPrintedP0ConstructedThrough_carries31
    (nz : A.potential ≠ 0)
    (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
      (F:=A.normalized.potential) (Source.presentation A e)) :
    ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz).carries
      (frozenPrintedPrimitiveMF31 A) (canonicalPrintedP0AmbientLabel31 e) :=
  CanonicalPrintedP0.through_carries31 e _ nz

#print axioms CanonicalPrintedP0.through_carries31
#print axioms canonicalPrintedP0ConstructedThrough_carries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
