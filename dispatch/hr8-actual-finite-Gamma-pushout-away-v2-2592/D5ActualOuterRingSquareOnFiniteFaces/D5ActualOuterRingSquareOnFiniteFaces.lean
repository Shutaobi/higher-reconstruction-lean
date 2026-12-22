import D5ActualOuterRingSquareAtPrincipal

/-! The same honest tensor square on a nonempty finite face. The
localization parameter is the product of the given actual pair
denominators on one anchor chart and the image of that same product
on the true inverse chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators
universe u v
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {R S : CommRingCat.{u}}

def ofExactSpecMapsFiniteIntersection
    (g : Y ⟶ X) (π : X ⟶ Spec (CommRingCat.of B)) (π' : Y ⟶ Spec (CommRingCat.of A))
    (j : Spec R ⟶ X) (k : Spec S ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (old : CommRingCat.of B ⟶ R) (new : CommRingCat.of A ⟶ S) (face : R ⟶ S)
    (H : IsPushout (CommRingCat.ofHom (algebraMap B A)) old new face)
    (oldChart : j ≫ π = Spec.map old) (newChart : k ≫ π' = Spec.map new)
    (across : k ≫ g = Spec.map face ≫ j) (same : g ⁻¹ᵁ j.opensRange = k.opensRange)
    {I : Type v} (U : I → X.Opens) (s : Finset I) {a : I} (ha : a ∈ s) (anchor : U a = j.opensRange)
    (d : I → R)
    (readU : ∀ b ∈ s, j ⁻¹ᵁ (U b) = PrimeSpectrum.basicOpen (d b))
    (readV : ∀ b ∈ s, k ⁻¹ᵁ (g ⁻¹ᵁ U b) = PrimeSpectrum.basicOpen (face.hom (d b))) :
    NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s)
      (nativeActualContractionGammaHom π) (nativeActualContractionGammaHom π') := by
  have hw : nativeAtlasFiniteIntersection U s ≤ j.opensRange :=
    anchor ▸ nativeAtlasFiniteIntersection_le U ha
  have oldRead := nativeAtlasFiniteIntersection_preimage_eq_principal j U s d readU
  have newRead := nativeAtlasFiniteIntersection_preimage_eq_principal k
    (fun b => g ⁻¹ᵁ U b) s (fun b => face.hom (d b)) readV
  have hprod : face.hom (∏ b ∈ s, d b) = ∏ b ∈ s, face.hom (d b) :=
    map_prod face.hom d s
  rw [← nativeAtlasFiniteIntersection_preimage, ← hprod] at newRead
  exact ofExactSpecMapsPrincipal g π π' j k old new face H oldChart newChart across same
    (nativeAtlasFiniteIntersection U s) hw (∏ b ∈ s, d b) oldRead newRead

#print axioms ofExactSpecMapsFiniteIntersection
end HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
end
