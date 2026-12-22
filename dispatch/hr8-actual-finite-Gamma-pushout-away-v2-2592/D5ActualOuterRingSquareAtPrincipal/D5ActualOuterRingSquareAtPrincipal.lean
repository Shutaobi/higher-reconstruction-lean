import D5ActualOuterRingSquareOfExactSpecMaps
import D5ActualFinitePrincipalHasActualSpec
import D5ActualAwayRingPushout

/-! Restrict the given chart base change to an actual principal
subopen and its true inverse open. One keeps the exact generator,
the exact morphism on its localization, and the original structure
sheaf pullback. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {R S : CommRingCat.{u}}

def ofExactSpecMapsPrincipal
    (g : Y ⟶ X) (π : X ⟶ Spec (CommRingCat.of B)) (π' : Y ⟶ Spec (CommRingCat.of A))
    (j : Spec R ⟶ X) (k : Spec S ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (old : CommRingCat.of B ⟶ R) (new : CommRingCat.of A ⟶ S) (face : R ⟶ S)
    (H : IsPushout (CommRingCat.ofHom (algebraMap B A)) old new face)
    (oldChart : j ≫ π = Spec.map old) (newChart : k ≫ π' = Spec.map new)
    (across : k ≫ g = Spec.map face ≫ j) (same : g ⁻¹ᵁ j.opensRange = k.opensRange)
    (U : X.Opens) (inside : U ≤ j.opensRange) (d : R)
    (readU : j ⁻¹ᵁ U = PrimeSpectrum.basicOpen d)
    (readV : k ⁻¹ᵁ (g ⁻¹ᵁ U) = PrimeSpectrum.basicOpen (face.hom d)) :
    NativeActualOuterRingSquare g U (nativeActualContractionGammaHom π) (nativeActualContractionGammaHom π') := by
  let L : CommRingCat.{u} := CommRingCat.of (Localization.Away d)
  let N : CommRingCat.{u} := CommRingCat.of (Localization.Away (face.hom d))
  let p : R ⟶ L := CommRingCat.ofHom (algebraMap R (Localization.Away d))
  let q : S ⟶ N := CommRingCat.ofHom (algebraMap S (Localization.Away (face.hom d)))
  let f : L ⟶ N := CommRingCat.ofHom (nativeActualAwayRingMap face.hom d)
  have loc : IsPushout face p q f := nativeActualAwayRingIsPushout face.hom d
  have joined : IsPushout (CommRingCat.ofHom (algebraMap B A)) (old ≫ p) (new ≫ q) f :=
    H.paste_vert loc
  let j' : Spec L ⟶ X := nativeActualSpecPrincipalInclusion d ≫ j
  let k' : Spec N ⟶ Y := nativeActualSpecPrincipalInclusion (face.hom d) ≫ k
  letI : IsOpenImmersion j' := by
    dsimp only [j']
    infer_instance
  letI : IsOpenImmersion k' := by
    dsimp only [k']
    infer_instance
  have hinside : g ⁻¹ᵁ U ≤ k.opensRange := by
    rw [← same]
    exact fun _ hx => inside hx
  have jRange : j'.opensRange = U := nativeActualPrincipalChartComposite_range j U d inside readU
  have kRange : k'.opensRange = g ⁻¹ᵁ U :=
    nativeActualPrincipalChartComposite_range k (g ⁻¹ᵁ U) (face.hom d) hinside readV
  have jRead : j' ≫ π = Spec.map (old ≫ p) := by
    simp only [j', p, nativeActualSpecPrincipalInclusion, Category.assoc, oldChart, Spec.map_comp]
  have kRead : k' ≫ π' = Spec.map (new ≫ q) := by
    simp only [k', q, nativeActualSpecPrincipalInclusion, Category.assoc, newChart, Spec.map_comp]
  have w : nativeActualSpecPrincipalInclusion (face.hom d) ≫ Spec.map face =
      Spec.map f ≫ nativeActualSpecPrincipalInclusion d := by
    simpa only [nativeActualSpecPrincipalInclusion, p, q, Spec.map_comp] using
      (congrArg (fun z : R ⟶ N => Spec.map z) loc.w)
  have baseRead : k' ≫ g = Spec.map f ≫ j' := by
    calc
      k' ≫ g = nativeActualSpecPrincipalInclusion (face.hom d) ≫ (k ≫ g) :=
        Category.assoc _ _ _
      _ = (nativeActualSpecPrincipalInclusion (face.hom d) ≫ Spec.map face) ≫ j := by
        rw [across, Category.assoc]
      _ = (Spec.map f ≫ nativeActualSpecPrincipalInclusion d) ≫ j := by rw [w]
      _ = Spec.map f ≫ j' := Category.assoc _ _ _
  have hm : g ⁻¹ᵁ j'.opensRange = k'.opensRange := by rw [jRange, kRange]
  have out := ofExactSpecMaps g π π' j' k' (old ≫ p) (new ≫ q) f joined jRead kRead baseRead hm
  simpa only [jRange] using out

#print axioms ofExactSpecMapsPrincipal
end HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
end
