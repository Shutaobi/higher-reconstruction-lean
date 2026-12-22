import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauMarks31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedForwardSquares31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0SupportedSplit31

/-! The actual τ of the same named Orlov chart carries the original
printed i, p to the existing canonical supported α∘i, pα⁻¹ split.
This is an equality of H⁰ morphisms using the actual normalization η.
The supported target arrows are read in the ambient full table. -/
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
local notation "a₀" => Source.regular_fibre A nz
private abbrev printedChartTauHZeroFunctor31 :=
  (p.cokerRoute31 (a₀)).originalHZeroEquiv31.functor
local notation "Hτ" => printedChartTauHZeroFunctor31 e nz p
local notation "ητ" => p.cokerEta31 (a₀)
local notation "Cₘ" => Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
local notation "Cϟ" => canonicalSigmaPrintedHZeroTarget31 k R
private abbrev printedTauP0AmbientObj31 : Cϟ := ⟨canonicalPrintedP0AmbientLabel31 e⟩
private abbrev printedTauResidueAmbientObj31 : Cϟ := ⟨(Srefc).residue⟩
local notation "P₀" => printedTauP0AmbientObj31 e
local notation "K₀" => printedTauResidueAmbientObj31 (k:=k) (R:=R)

local notation "Σ₀" => canonicalSigmaPrintedFunctor31 e nz
local notation "u₀" => canonicalSigmaPrintedPartImageIso31 e nz
local notation "v₀" => canonicalSigmaPrintedPointImageIso31 e nz
local notation "uτ" => canonicalPrintedTauP0Iso31 e nz p
local notation "vτ" => canonicalPrintedTauPointIso31 e nz p
private abbrev printedTauAmbientInc31 : P₀ ⟶ K₀ := canonicalPrintedSupportedP0Inc31 e nz
private abbrev printedTauAmbientRet31 : K₀ ⟶ P₀ := canonicalPrintedSupportedP0Ret31 e nz
local notation "I₀" => printedTauAmbientInc31 e nz
local notation "R₀" => printedTauAmbientRet31 e nz

theorem canonicalPrintedTauP0IncForwardSquare31 :
    (Hτ).map (canonicalSigmaPrintedIncClass31 A) ≫ (vτ).hom = (uτ).hom ≫ I₀ := by
  let i := canonicalSigmaPrintedIncClass31 A
  let η := ητ
  let u := u₀
  let v := v₀
  have hn := η.hom.naturality i
  have hi : (Σ₀).map i ≫ v.hom = u.hom ≫ I₀ := canonicalSigmaPrintedIncForwardSquare31 e nz
  change (Hτ).map i ≫ (η.hom.app _ ≫ v.hom) = (η.hom.app _ ≫ u.hom) ≫ I₀
  calc
    _ = ((Hτ).map i ≫ η.hom.app _) ≫ v.hom := (Category.assoc _ _ _).symm
    _ = (η.hom.app _ ≫ (Σ₀).map i) ≫ v.hom := congrArg (fun f => f ≫ v.hom) hn
    _ = (η.hom.app _ ≫ u.hom) ≫ I₀ := by
      simp only [Category.assoc,hi]

theorem canonicalPrintedTauP0RetForwardSquare31 :
    (Hτ).map (canonicalSigmaPrintedRetClass31 A) ≫ (uτ).hom = (vτ).hom ≫ R₀ := by
  let r := canonicalSigmaPrintedRetClass31 A
  let η := ητ
  let u := u₀
  let v := v₀
  have hn := η.hom.naturality r
  have hr : (Σ₀).map r ≫ u.hom = v.hom ≫ R₀ := canonicalSigmaPrintedRetForwardSquare31 e nz
  change (Hτ).map r ≫ (η.hom.app _ ≫ u.hom) = (η.hom.app _ ≫ v.hom) ≫ R₀
  calc
    _ = ((Hτ).map r ≫ η.hom.app _) ≫ u.hom := (Category.assoc _ _ _).symm
    _ = (η.hom.app _ ≫ (Σ₀).map r) ≫ u.hom := congrArg (fun f => f ≫ u.hom) hn
    _ = (η.hom.app _ ≫ v.hom) ≫ R₀ := by
      simp only [Category.assoc,hr]

#print axioms canonicalPrintedTauP0IncForwardSquare31
#print axioms canonicalPrintedTauP0RetForwardSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
