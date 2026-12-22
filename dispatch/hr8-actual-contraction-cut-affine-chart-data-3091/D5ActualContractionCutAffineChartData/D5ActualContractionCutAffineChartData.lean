import D5ActualContractionCutOnAffineFrames
import D5ActualPrincipalAtlasOverlapData

/-! The actual principal cut of an original affine chart has the specified
localization ring, and its actual range and opposite-chart preimages
use the original denominator and original pair maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}} {T : X.Modules}

def nativeActualContractionCutAffineChart (j : Spec A ⟶ X) (b : R ⟶ A) (e : R) :
    Spec (CommRingCat.of (Localization.Away (b.hom e))) ⟶ X :=
  nativeSpecPrincipalImmersion A (b.hom e) ≫ j

instance nativeActualContractionCutAffineChart_isOpen
    (j : Spec A ⟶ X) [IsOpenImmersion j] (b : R ⟶ A) (e : R) :
    IsOpenImmersion (nativeActualContractionCutAffineChart j b e) := by
  dsimp [nativeActualContractionCutAffineChart]
  infer_instance

theorem nativeActualContractionCutAffineChart_range
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (e : R) :
    (nativeActualContractionCutAffineChart j b e).opensRange =
      π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ j.opensRange := by
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ j.opensRange
  have pre : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen (b.hom e) := by
    change (j ≫ π) ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ j ⁻¹ᵁ j.opensRange = _
    rw [read, j.preimage_opensRange, inf_top_eq]
    exact nativeSpecBasePrincipal_preimage b e
  exact nativeActualPrincipalImmersion_range j W (b.hom e) inf_le_right pre

theorem nativeActualContractionCutAffineChart_other_preimage
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (e : R)
    (U' : X.Opens) (d : A) (pre : j ⁻¹ᵁ U' = PrimeSpectrum.basicOpen d) :
    (nativeActualContractionCutAffineChart j b e) ⁻¹ᵁ
      (π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ U') =
        PrimeSpectrum.basicOpen (algebraMap A (Localization.Away (b.hom e)) d) := by
  let k := nativeActualContractionCutAffineChart j b e
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e)
  have same : k.opensRange = W ⊓ j.opensRange :=
    nativeActualContractionCutAffineChart_range j π b read e
  have all : k ⁻¹ᵁ W = ⊤ := by
    apply top_unique
    intro x _
    have hx : k.base x ∈ k.opensRange := ⟨x, rfl⟩
    rw [same] at hx
    exact hx.1
  change k ⁻¹ᵁ W ⊓ k ⁻¹ᵁ U' = _
  rw [all, top_inf_eq]
  change (nativeSpecPrincipalImmersion A (b.hom e)) ⁻¹ᵁ (j ⁻¹ᵁ U') = _
  rw [pre]
  exact nativeSpecBasePrincipal_preimage
    (CommRingCat.ofHom (algebraMap A (Localization.Away (b.hom e)))) d

def nativeActualContractionCutAffineOverlapData
    (π : X ⟶ Spec R) (j : Spec A ⟶ X) [IsOpenImmersion j]
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (e : R)
    (U' : X.Opens) (d : A) (pre : j ⁻¹ᵁ U' = PrimeSpectrum.basicOpen d)
    (point : NativeActualTPointwiseSplit T j.opensRange) :
    NativeOriginalAtlasOverlapData T (π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ j.opensRange)
      (π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ U') :=
  nativeActualPrincipalAtlasOverlapData T _ _ (nativeActualContractionCutAffineChart j b e)
    (nativeActualContractionCutAffineChart_range j π b read e).symm
    (algebraMap A (Localization.Away (b.hom e)) d)
    (nativeActualContractionCutAffineChart_other_preimage j π b read e U' d pre)
    (point.onSubopen inf_le_right)

#print axioms nativeActualContractionCutAffineChart
#print axioms nativeActualContractionCutAffineChart_range
#print axioms nativeActualContractionCutAffineChart_other_preimage
#print axioms nativeActualContractionCutAffineOverlapData
end HigherReconstruction.D5ActualAffine
end
