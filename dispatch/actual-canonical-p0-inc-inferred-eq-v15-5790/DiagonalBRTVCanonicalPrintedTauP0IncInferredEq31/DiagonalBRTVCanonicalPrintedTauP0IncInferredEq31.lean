import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauArrowImages31

/-! Compare the two fixed inclusion terms only after each has received
its own inferred Hom type. In particular the verified 5594 image is
not elaborated against a newly expanded dependent map argument. -/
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

theorem canonicalPrintedTauP0IncInferredEq31 :
    let image := canonicalPrintedTauP0IncImage31 (A := A) e nz p
    let literal := ((p.cokerRoute31 (Source.regular_fibre A nz)).originalHZeroEquiv31.functor).map
      (X := (⟨frozenPrintedPartLabel31 A⟩ : Cₘ))
      (Y := (⟨frozenPrintedWholeLabel31 A⟩ : Cₘ)) (canonicalSigmaPrintedIncClass31 A)
    image = literal := rfl

#print axioms canonicalPrintedTauP0IncInferredEq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
