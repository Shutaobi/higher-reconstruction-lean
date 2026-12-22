import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralTypedProjection31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedSelectedAlphaRefRead31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralNativeMatches31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedIncInverseImageSquare31

/-! The precise closed i-square in the typed actual H3 ordinary
projection. Generic map read is established separately; never unfold
the printed α or p₀ labels when transporting their map equation. -/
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
variable [IsLocalRing R]

theorem canonicalSigmaPrintedLiteralProjectedAlphaIncSquare31 :
    canonicalSigmaPrintedIncClass31 A ≫
      Table.degreeZero (canonicalSigmaPrintedLiteralPointMatch31 e nz hEquiv).f =
      Table.degreeZero (canonicalSigmaPrintedLiteralPartMatch31 e nz hEquiv).f ≫
        (canonicalSigmaPrintedLiteralTypedProjection31 e nz hEquiv).map
          (canonicalSigmaPrintedSelectedAlphaArrow31 e) := by
  letI := hEquiv
  let G := (canonicalSigmaPrintedEquivalence31 e nz).inverse
  let Q := canonicalSigmaPrintedProjection31 k R
  let X : OriginalCohCat31 R := ⟨rawFrozenPrintedPartCoh31 e⟩
  let Y : OriginalCohCat31 R := ⟨Coh.residue R⟩
  let f : X ⟶ Y := canonicalSigmaPrintedSelectedAlphaArrow31 e
  let g : Q.obj X ⟶ Q.obj Y := canonicalPrintedP0IntoResidue31 e nz
  have hraw : Q.map f = g := canonicalSigmaPrintedSelectedAlphaRefRead31 e nz
  have hmap : G.map (Q.map f) = G.map g :=
    congrArg (fun h : Q.obj X ⟶ Q.obj Y => G.map h) hraw
  have hκ :
      Table.degreeZero (canonicalSigmaPrintedLiteralPointMatch31 e nz hEquiv).f =
        (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom :=
    canonicalSigmaPrintedPointNativeMatch_f31 e nz
  have hₚ :
      Table.degreeZero (canonicalSigmaPrintedLiteralPartMatch31 e nz hEquiv).f =
        (canonicalSigmaPrintedPartInverseImageIso31 e nz).hom :=
    canonicalSigmaPrintedPartNativeMatch_f31 e nz
  rw [hκ, hₚ]
  exact (canonicalSigmaPrintedIncInverseImageSquare31 e nz).trans
    (congrArg (fun h => (canonicalSigmaPrintedPartInverseImageIso31 e nz).hom ≫ h) hmap.symm)

#print axioms canonicalSigmaPrintedLiteralProjectedAlphaIncSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
