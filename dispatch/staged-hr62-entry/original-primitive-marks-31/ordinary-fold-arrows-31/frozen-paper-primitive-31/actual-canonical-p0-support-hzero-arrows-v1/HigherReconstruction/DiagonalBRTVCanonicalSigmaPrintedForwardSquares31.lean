import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedNaturality31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31

/-! The original printed inclusion and retraction, read in the
forward direction of the literal canonical Σ. Use the same two
coordinate/PV isomorphisms and actual raw arrows as at the supported
split, not new identifications or inverse-equivalence choices. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
local notation "Σ₀" => canonicalSigmaPrintedFunctor31 e nz
local notation "u₀" => canonicalSigmaPrintedPartImageIso31 e nz
local notation "v₀" => canonicalSigmaPrintedPointImageIso31 e nz

theorem canonicalSigmaPrintedIncForwardSquare31 :
    (Σ₀).map (canonicalSigmaPrintedIncClass31 A) ≫ (v₀).hom =
      (u₀).hom ≫ canonicalPrintedP0IntoResidue31 e nz := by
  let u := u₀
  let v := v₀
  let f := (Σ₀).map (canonicalSigmaPrintedIncClass31 A)
  let j := canonicalPrintedP0IntoResidue31 e nz
  have hf : (u.inv ≫ f) ≫ v.hom = j := canonicalSigmaPrintedAlphaInc31 e nz
  calc
    f ≫ v.hom = u.hom ≫ ((u.inv ≫ f) ≫ v.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := congrArg (fun g => u.hom ≫ g) hf

theorem canonicalSigmaPrintedRetForwardSquare31 :
    (Σ₀).map (canonicalSigmaPrintedRetClass31 A) ≫ (u₀).hom =
      (v₀).hom ≫ canonicalPrintedResidueToP031 e nz := by
  let q := canonicalSigmaPrintedProjection31 k R
  let c := q.mapIso ((foldedPVCoherentIso31 k (Source.presentation A e)
    A.normalized.chart.hb).symm)
  let u := u₀
  let v := v₀
  let p := (Σ₀).map (canonicalSigmaPrintedRetClass31 A)
  let s := q.map (printedRetOrdinaryArrow31 e)
  have hn : s ≫ u.inv = c.hom ≫ p := canonicalSigmaPrintedRet_natural31 e nz
  have hr : canonicalPrintedResidueToP031 e nz = v.inv ≫ (c.inv ≫ s) := by
    exact Category.assoc _ _ _
  calc
    p ≫ u.hom = (c.inv ≫ (c.hom ≫ p)) ≫ u.hom := by
      simp only [Iso.inv_hom_id_assoc]
    _ = (c.inv ≫ (s ≫ u.inv)) ≫ u.hom :=
      congrArg (fun g => (c.inv ≫ g) ≫ u.hom) hn.symm
    _ = c.inv ≫ s := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = v.hom ≫ (v.inv ≫ (c.inv ≫ s)) := by
      simp only [Iso.hom_inv_id_assoc]
    _ = _ := congrArg (fun g => v.hom ≫ g) hr.symm

#print axioms canonicalSigmaPrintedIncForwardSquare31
#print axioms canonicalSigmaPrintedRetForwardSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
