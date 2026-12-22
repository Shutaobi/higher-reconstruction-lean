import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionIso
import HigherReconstruction.HR67SameFFiniteCechBaseCutSchemeSquares

/-! On the same old inverse-image slot, restricting the base open
and comparing into the original cut cover commute on every section.
The old map is the literal restriction on the old open of U_I;
the new map uses the actual inclusion f⁻¹(W') → f⁻¹(W). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechBaseCutSectionIso_base_restriction (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (a : W' ≤ W) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let S := (U.ι ≫ f) ⁻¹ᵁ W
    let T := (U.ι ≫ f) ⁻¹ᵁ W'
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
    let D := nativeSameFFiniteCechBaseCutSlotOpen f W' s
    let p : T ≤ S := (U.ι ≫ f).preimage_le_preimage_of_le a
    let q := X.homOfLE (f.preimage_le_preimage_of_le a)
    let hQ : D ≤ q ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f a s).ge
    (U : Scheme).presheaf.map (homOfLE p).op ≫ (nativeSameFFiniteCechBaseCutSectionIso f W' s).hom =
      (nativeSameFFiniteCechBaseCutSectionIso f W s).hom ≫ q.appLE C D hQ := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let S := (U.ι ≫ f) ⁻¹ᵁ W
  let T := (U.ι ≫ f) ⁻¹ᵁ W'
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W' s
  let p : T ≤ S := (U.ι ≫ f).preimage_le_preimage_of_le a
  let q := X.homOfLE (f.preimage_le_preimage_of_le a)
  let hP : T ≤ (𝟙 (U : Scheme)) ⁻¹ᵁ S := p
  let hQ : D ≤ q ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f a s).ge
  have h : Scheme.Hom.appLE (𝟙 (U : Scheme)) S T hP = (U : Scheme).presheaf.map (homOfLE p).op := by
    change Scheme.Hom.app (𝟙 (U : Scheme)) S ≫ (U : Scheme).presheaf.map (homOfLE p).op = _
    rw [Scheme.id_app, Category.id_comp]
  have hsq := nativeSameFCechCutSectionsOfOverIso_resLE_square (𝟙 (U : Scheme)) q S T C D hP hQ
    (nativeSameFFiniteCechBaseCutSlotIso f W s) (nativeSameFFiniteCechBaseCutSlotIso f W' s)
    (nativeSameFFiniteCechBaseCutSlotIso_base f a s)
  simpa only [h, nativeSameFFiniteCechBaseCutSectionIso] using hsq

#print axioms nativeSameFFiniteCechBaseCutSectionIso_base_restriction
end HigherReconstruction.D5ActualAffine
end
