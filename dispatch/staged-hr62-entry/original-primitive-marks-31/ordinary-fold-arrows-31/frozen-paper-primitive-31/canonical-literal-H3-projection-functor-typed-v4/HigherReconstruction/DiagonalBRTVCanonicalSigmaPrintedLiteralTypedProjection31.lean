import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralMapRead31

/-! Factor the actual H3 ordinary projection once as a typed functor.
The map read is generic, so no normalization of the concrete printed
α matrix is needed when taking a morphism of this category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)

def canonicalSigmaPrintedLiteralTypedProjection31 :
    OriginalCohCat31 R ⥤ Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) := by
  letI := hEquiv
  exact (canonicalSigmaPrintedProjection31 k R) ⋙ (canonicalSigmaPrintedEquivalence31 e nz).inverse

theorem canonicalSigmaPrintedLiteralTypedProjection_fromMap31 {X Y : Coh R}
    (f : X.M →ₗ[R] Y.M) :
    (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).coh.fromMap (M:=X) (N:=Y) f =
      (canonicalSigmaPrintedLiteralTypedProjection31 e nz hEquiv).map
        (show (⟨X⟩ : OriginalCohCat31 R) ⟶ ⟨Y⟩ from f) :=
  canonicalSigmaPrintedLiteralMapRead31 e nz hEquiv (X:=X) (Y:=Y) f

#print axioms canonicalSigmaPrintedLiteralTypedProjection31
#print axioms canonicalSigmaPrintedLiteralTypedProjection_fromMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
