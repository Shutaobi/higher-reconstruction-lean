import D5ActualContractionCutOnAffineOverlap
import D5ActualContractionTopSectionsRestrictBase
import D5ActualPrincipalCoverSectionLocalization
import D5ActualSectionFlatEqualizerDescent

/-! The same actual global sections restrict to a localization
on the inverse of a principal target open. The literal affine
cover and its actual pair overlaps give the two equalizer rows;
all the denominators come from the specified contraction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {R : CommRingCat.{u}} {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualContractionTopSectionRestrict_of_finiteAffineAtlas
    (π : X ⟶ Spec R) (T : X.Modules) (U : I → X.Opens)
    (A : I → CommRingCat.{u}) (j : ∀ l, Spec (A l) ⟶ X) [∀ l, IsOpenImmersion (j l)]
    (same : ∀ l, U l = (j l).opensRange)
    (cover : (⨆ l, U l) = ⊤)
    (b : ∀ l, R ⟶ A l) (read : ∀ l, j l ≫ π = Spec.map (b l))
    (d : ∀ l, I → A l) (pair : ∀ l l', j l ⁻¹ᵁ (U l') = PrimeSpectrum.basicOpen (d l l'))
    (frames : ∀ l, NativeActualTPointwiseSplit T (U l)) (a : R) :
    let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen a)
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
    letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
    IsLocalizedModule (Submonoid.powers a) (nativeActualContractionTopSectionRestrict π W T) := by
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen a)
  let S := Submonoid.powers (nativeActualContractionGammaHom π a)
  let hU (l : I) : U l ≤ ⊤ := le_top
  have full : (⊤ : X.Opens) ≤ ⨆ l, U l := le_of_eq cover.symm
  apply nativeActualContractionTopSectionRestrict_localizes π W T a
  refine nativeActualSections_localized_of_finite_cover ⊤ W le_top U hU full T S ?_ ?_
  · intro l
    have loc := nativeActualContractionSections_localized_on_affine_cut
      (j l) π (b l) (read l) a T (same l ▸ frames l)
    simpa only [nativeActualCutCover, same l] using loc
  · intro p
    let V := nativeActualCoverPair U p
    have hV : V ≤ (j p.1).opensRange := inf_le_left.trans (le_of_eq (same p.1))
    have pre : j p.1 ⁻¹ᵁ V = PrimeSpectrum.basicOpen (d p.1 p.2) := by
      change (j p.1) ⁻¹ᵁ (U p.1) ⊓ (j p.1) ⁻¹ᵁ (U p.2) = _
      rw [same p.1, (j p.1).preimage_opensRange, top_inf_eq, pair p.1 p.2]
    let Property (Z : X.Opens) :=
      ∀ hZ : Z ≤ V, NativeActualSectionFaceLocalizesAtOriginal ⊤ V Z le_top hZ T S
    have loc : Property (W ⊓ V) := fun _ =>
      nativeActualContractionSections_localized_on_overlap_cut (j p.1) π (b p.1) (read p.1) a
        V (d p.1 p.2) hV pre T (same p.1 ▸ frames p.1)
    have trg : Property (nativeActualCoverPair (nativeActualCutCover W U) p) :=
      (nativeActualCutCover_pair_eq_inter W U p).symm ▸ loc
    exact trg (nativeActualCutCover_pair_into W U p)

#print axioms nativeActualContractionTopSectionRestrict_of_finiteAffineAtlas
end HigherReconstruction.D5ActualAffine
end
