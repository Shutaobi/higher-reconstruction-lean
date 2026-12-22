import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauArrowImages31
import HigherReconstruction.DiagonalBRTVTypedFunctorMapRead31

/-! Expose the definitional map reads of the two existing 5594
images at the *literal* Fold labels. No original support cutoff or
ambient square application is needed to type either equality. -/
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

abbrev canonicalPrintedTauLiteralHZero31 :=
  (p.cokerRoute31 (Source.regular_fibre A nz)).originalHZeroEquiv31.functor

local notation "Hτ" => canonicalPrintedTauLiteralHZero31 e nz p
local notation "Cₘ" => Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)

theorem canonicalPrintedTauP0IncLiteralMapRead31 :
    typedFunctorMapRead31 (Hτ)
      (X:=(⟨frozenPrintedPartLabel31 A⟩ : Cₘ)) (Y:=(⟨frozenPrintedWholeLabel31 A⟩ : Cₘ))
      (canonicalSigmaPrintedIncClass31 A) (canonicalPrintedTauP0IncImage31 e nz p) := rfl

theorem canonicalPrintedTauP0RetLiteralMapRead31 :
    typedFunctorMapRead31 (Hτ)
      (X:=(⟨frozenPrintedWholeLabel31 A⟩ : Cₘ)) (Y:=(⟨frozenPrintedPartLabel31 A⟩ : Cₘ))
      (canonicalSigmaPrintedRetClass31 A) (canonicalPrintedTauP0RetImage31 e nz p) := rfl

#print axioms canonicalPrintedTauP0IncLiteralMapRead31
#print axioms canonicalPrintedTauP0RetLiteralMapRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
