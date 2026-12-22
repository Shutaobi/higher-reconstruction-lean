import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauArrowImages31
import HigherReconstruction.DiagonalBRTVTypedFunctorMapRead31

/-! Read only the indicated original 5594 image at its fixed literal
Fold endpoints. The category parameters of the generic 5669 predicate
are fixed before its arrows are supplied. This uses no support chart
or ambient square. -/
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

local notation "Cₘ" => Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)
local notation "Cϟ" => canonicalSigmaPrintedHZeroTarget31 k R

abbrev canonicalPrintedTauLiteralHZero31 : Cₘ ⥤ Cϟ :=
  (p.cokerRoute31 (Source.regular_fibre A nz)).originalHZeroEquiv31.functor

theorem canonicalPrintedTauP0IncLiteralMapRead31 :
    typedFunctorMapRead31 (C := Cₘ) (D := Cϟ)
      (X := (⟨frozenPrintedPartLabel31 A⟩ : Cₘ))
      (Y := (⟨frozenPrintedWholeLabel31 A⟩ : Cₘ))
      (canonicalPrintedTauLiteralHZero31 e nz p)
      (canonicalSigmaPrintedIncClass31 A) (canonicalPrintedTauP0IncImage31 e nz p) := rfl

#print axioms canonicalPrintedTauP0IncLiteralMapRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
