import D5ActualPublishedCentralAugmentedSameBundle
import HigherReconstruction.D5GeoTilting

/-! A named affine derived adjunction, not the vanishing of the
Cech cochains, supplies generation. It must be the derived
pullback/pushforward of the actual cartesian central cut and carry
the exact chosen completed sheaf to the same T′ used by the
checked augmentation. The section models remain explicit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem actualCentralDetects_of_iso {E : Type*} [Category E] {S : ℤ → E ⥤ E}
    {a b : E} (e : a ≅ b) (h : Detects S a) : Detects S b := by
  intro x hx
  apply h x
  intro n
  letI := hx n
  refine ⟨fun f g => ?_⟩
  have z : e.inv ≫ f = e.inv ≫ g := Subsingleton.elim _ _
  calc
    f = e.hom ≫ e.inv ≫ f := (Iso.hom_inv_id_assoc e f).symm
    _ = e.hom ≫ e.inv ≫ g := congrArg (fun k => e.hom ≫ k) z
    _ = g := Iso.hom_inv_id_assoc e g

theorem nativeD5PublishedCentralTilts_from_same_affine_pullback
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (point' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (old : nativeActualOriginalAugmentedRow (nativeD5PublishedCompletedCechFaces K c i hi T point)
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)))
    {D E : Type*} [Category D] [Category E] [HasZeroMorphisms E]
    (embed : (publishedIndependentCompleted K c i hi).Modules ⥤ D)
    (embed' : (publishedCompletedCentralSurface K c i hi).Modules ⥤ E)
    {S : ℤ → D ⥤ D} {S' : ℤ → E ⥤ E}
    {L : D ⥤ E} {G : E ⥤ D} [G.ReflectsIsomorphisms]
    (adj : L ⊣ G) (shift : ∀ n, S' n ⋙ G ≅ G ⋙ S n)
    (same : L.obj (embed.obj T) ≅ embed'.obj T')
    (completedGen : Detects S (embed.obj T))
    (negative : ∀ n : ℤ, n < 0 → Subsingleton (embed'.obj T' ⟶ (S' n).obj (embed'.obj T')))
    (positiveComparison :
      let U := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi)
      let a := nativeD5PublishedCentralGamma K c i hi
      let P := nativeD5PublishedCentralInverseCechFaces K c i hi T' point'
      letI : ∀ s, Algebra (centralRing K) (NativeActualCechEndSlot U T' s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T'
      let e := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed'.obj T' ⟶ (S' ((n : ℤ)+1)).obj (embed'.obj T')) ≃
        positive (delta e 0) (fun k => delta e (k+1)) n) :
    Tilts S' (embed'.obj T') := by
  have gen : Detects S' (embed'.obj T') := actualCentralDetects_of_iso same (Generation.pull adj shift completedGen)
  let U := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
    (nativeD5PublishedCompletedOrderedAtlas K c i hi)
  let a := nativeD5PublishedCentralGamma K c i hi
  let P := nativeD5PublishedCentralInverseCechFaces K c i hi T' point'
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra a T'
  letI : ∀ s, Algebra (centralRing K) (NativeActualCechEndSlot U T' s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T'
  let e := (P.nonemptyRestrictions a).asStrict.edges
  have row : Augmented (nativeActualCechOriginalAugmentation T' U a).toLinearMap (delta e 0) (fun n => delta e (n+1)) :=
    nativeD5PublishedCentralAugmented_from_same_completed K c i hi T T' point point' η hη old
  exact Generation.tilts gen row negative positiveComparison

#print axioms nativeD5PublishedCentralTilts_from_same_affine_pullback
end HigherReconstruction.D5ActualAffine
end
