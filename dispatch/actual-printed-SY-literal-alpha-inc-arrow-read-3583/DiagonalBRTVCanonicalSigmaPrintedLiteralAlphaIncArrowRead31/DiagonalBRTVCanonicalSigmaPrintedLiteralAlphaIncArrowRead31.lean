import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralMapRead31

/-! The selected coherent arrow in the actual literal chart: make both
source and target of the raw coherent map explicit before instantiating
the generic H3 read. Keep the same α∘i and same inverse Σ throughout. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
set_option maxRecDepth 4700

variable [IsLocalRing R]

theorem canonicalSigmaPrintedLiteralAlphaIncArrow_read31 :
    canonicalSigmaPrintedLiteralAlphaIncArrow31 e nz hEquiv =
      (letI := hEquiv
       (canonicalSigmaPrintedEquivalence31 e nz).inverse.map (canonicalPrintedP0IntoResidue31 e nz)) := by
  letI := hEquiv
  let G := (canonicalSigmaPrintedEquivalence31 e nz).inverse
  let q := canonicalSigmaPrintedProjection31 k R
  let X : OriginalCohCat31 R := ⟨rawFrozenPrintedPartCoh31 e⟩
  let Y : OriginalCohCat31 R := ⟨Coh.residue R⟩
  let f : X ⟶ Y := canonicalSigmaPrintedSelectedAlphaArrow31 e
  let g : q.obj X ⟶ q.obj Y := canonicalPrintedP0IntoResidue31 e nz
  have hraw : q.map f = g :=
    (canonicalSigmaPrintedProjection_map_rewrap31 (k:=k) f).trans
      (canonicalPrintedP0IntoResidue_read31 e nz).symm
  have htyped : canonicalSigmaPrintedLiteralAlphaIncArrow31 e nz hEquiv = G.map (q.map f) :=
    canonicalSigmaPrintedLiteralMapRead31 e nz hEquiv
      (X:=rawFrozenPrintedPartCoh31 e) (Y:=Coh.residue R) f
  have hmap : G.map (q.map f) = G.map g :=
    congrArg (fun x : q.obj X ⟶ q.obj Y => G.map x) hraw
  exact htyped.trans hmap

#print axioms canonicalSigmaPrintedLiteralAlphaIncArrow_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
