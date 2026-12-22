import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31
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

#print axioms canonicalSigmaPrintedIncForwardSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
