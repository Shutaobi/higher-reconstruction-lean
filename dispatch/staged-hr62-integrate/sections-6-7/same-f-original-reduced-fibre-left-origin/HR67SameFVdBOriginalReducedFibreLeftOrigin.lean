import HigherReconstruction.HR67SameFNativeMarkedP1LeftOrigin
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedProjectiveLine

/-! The specific marked k-point [1:0] transported to the original
glued reduced fibre. Its map is over the literal residue base, and
the distinguished point for the local-window proof is in the actual
left chart. We do not change the chosen projective-line comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)
  (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)
  (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))

def nativeSameFVdBOriginalReducedFibreLeftOriginMap :
    lineBase (NativeSameFClosedResidueRing R) ⟶ nativeSameFOriginalReducedClosedFibreGlued f :=
  nativeSameFMarkedP1LeftOriginMap (NativeSameFClosedResidueRing R) ≫
    (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).inv

theorem nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked :
    nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a ≫
        (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).hom =
      nativeSameFMarkedP1LeftOriginMap (NativeSameFClosedResidueRing R) := by
  rw [nativeSameFVdBOriginalReducedFibreLeftOriginMap, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem nativeSameFVdBOriginalReducedFibreLeftOriginMap_overResidue
    (ha : a.hom ≫ lineToBase (NativeSameFClosedResidueRing R) =
      j ≫ nativeSameFOriginalClosedFibre_toResidue f) :
    nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a ≫
        nativeSameFOriginalReducedClosedFibreGluedToResidue f =
      𝟙 (lineBase (NativeSameFClosedResidueRing R)) := by
  rw [← nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso_overResidue f C j hC hj a ha,
    ← Category.assoc, nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked,
    nativeSameFMarkedP1LeftOriginMap_toBase]

theorem nativeSameFVdBOriginalReducedFibreLeftOriginMap_left_range
    (z : lineBase (NativeSameFClosedResidueRing R)) :
    (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).hom.base
        ((nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a).base z) ∈
      Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base := by
  rw [← Scheme.comp_base_apply, nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked]
  refine ⟨(nativeSameFMarkedP1LeftOriginAffineMap (NativeSameFClosedResidueRing R)).base z, ?_⟩
  rw [nativeSameFMarkedP1LeftOriginMap, Scheme.comp_base_apply]

#print axioms nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked
#print axioms nativeSameFVdBOriginalReducedFibreLeftOriginMap_overResidue
#print axioms nativeSameFVdBOriginalReducedFibreLeftOriginMap_left_range
end HigherReconstruction.D5ActualAffine
end
