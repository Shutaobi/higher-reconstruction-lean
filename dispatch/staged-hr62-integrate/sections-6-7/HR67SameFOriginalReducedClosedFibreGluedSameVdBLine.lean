import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedProjectiveLine
import HigherReconstruction.HR67SameFActualModuleDirectImageCompositeIso
import HigherReconstruction.HR67SameFActualModuleDirectImageIso
import D5ActualRelativeSectionUnitCanonicalComposite

/-! Transport the same restricted Van den Bergh line of the original
map. The named degree-one comparison and the ordinary units are explicit
inputs. The equality of scheme maps is the actual over-X comparison of
the named reduction with the original glued one. No line is chosen by
a dimension count, and this file does not construct O(1) or assert the
geometric hypotheses of the article. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)
  (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)
  (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))

abbrev nativeSameFOriginalReducedClosedFibreGluedRestriction (LC : C.Modules) :
    (nativeSameFOriginalReducedClosedFibreGlued f).Modules :=
  nativeActualModuleDirectImage
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).inv LC

def nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneLineIso
    {LC : C.Modules} (Oone : (markedP1 (NativeSameFClosedResidueRing R)).Modules)
    (u : LC ≅ nativeActualModuleDirectImage a.inv Oone) :
    nativeSameFOriginalReducedClosedFibreGluedRestriction f C j hC hj LC ≅
      nativeActualModuleDirectImage
        (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).inv Oone := by
  let e := nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj
  change nativeActualModuleDirectImage e.inv LC ≅ nativeActualModuleDirectImage (a.inv ≫ e.inv) Oone
  exact (nativeSameFActualModuleDirectImageIso e.inv u).trans
    (nativeSameFActualModuleDirectImageCompositeIso e.inv a.inv Oone).symm

variable {L : X.Modules} {LC : C.Modules}
  (η : NativeActualRelativeSectionUnit (j ≫ nativeSameFOriginalClosedFibre_toX f) L LC)
  (θ : NativeActualRelativeSectionUnit
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).hom
    LC (nativeSameFOriginalReducedClosedFibreGluedRestriction f C j hC hj LC))

def nativeSameFOriginalReducedClosedFibreGluedSameLineUnit :
    NativeActualRelativeSectionUnit (nativeSameFOriginalReducedClosedFibreGluedToX f) L
      (nativeSameFOriginalReducedClosedFibreGluedRestriction f C j hC hj LC) :=
  nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overX f C j hC hj ▸
    η.alongComposite θ

theorem nativeSameFOriginalReducedClosedFibreGluedSameLineUnit_isCanonical
    (hη : η.IsCanonicalPullbackUnit) (hθ : θ.IsCanonicalPullbackUnit) :
    (nativeSameFOriginalReducedClosedFibreGluedSameLineUnit f C j hC hj η θ).IsCanonicalPullbackUnit :=
  transport_isCanonicalPullbackUnit
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overX f C j hC hj)
    (η.alongComposite θ) (alongComposite_isCanonicalPullbackUnit η θ hη hθ)

def nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneUnit
    (Oone : (markedP1 (NativeSameFClosedResidueRing R)).Modules)
    (u : LC ≅ nativeActualModuleDirectImage a.inv Oone) :
    NativeActualRelativeSectionUnit (nativeSameFOriginalReducedClosedFibreGluedToX f) L
      (nativeActualModuleDirectImage
        (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).inv Oone) :=
  (nativeSameFOriginalReducedClosedFibreGluedSameLineUnit f C j hC hj η θ).postcompose
    (nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneLineIso f C j hC hj a Oone u).hom

theorem nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneUnit_isCanonical
    (hη : η.IsCanonicalPullbackUnit) (hθ : θ.IsCanonicalPullbackUnit)
    (Oone : (markedP1 (NativeSameFClosedResidueRing R)).Modules)
    (u : LC ≅ nativeActualModuleDirectImage a.inv Oone) :
    (nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneUnit f C j hC hj a η θ Oone u).IsCanonicalPullbackUnit := by
  let ξ := nativeSameFOriginalReducedClosedFibreGluedSameLineUnit f C j hC hj η θ
  let d := nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneLineIso f C j hC hj a Oone u
  have hξ : ξ.IsCanonicalPullbackUnit :=
    nativeSameFOriginalReducedClosedFibreGluedSameLineUnit_isCanonical f C j hC hj η θ hη hθ
  change (ξ.postcompose d.hom).IsCanonicalPullbackUnit
  intro P
  let e : (_ ⟶ P) ≃ (_ ⟶ P) :=
    { toFun := fun v => d.hom ≫ v
      invFun := fun v => d.inv ≫ v
      left_inv := fun v => by rw [← Category.assoc, d.inv_hom_id, Category.id_comp]
      right_inv := fun v => by rw [← Category.assoc, d.hom_inv_id, Category.id_comp] }
  have b : Function.Bijective (fun v => ξ.postcompose (e v)) := (hξ P).comp e.bijective
  have read (v : _ ⟶ P) :
      ξ.postcompose (e v) = (ξ.postcompose d.hom).postcompose v :=
    ξ.postcompose_comp d.hom v
  constructor
  · intro v w h
    apply b.1
    exact (read v).trans (h.trans (read w).symm)
  · intro w
    obtain ⟨v, hv⟩ := b.2 w
    exact ⟨v, (read v).symm.trans hv⟩

#print axioms nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneLineIso
#print axioms nativeSameFOriginalReducedClosedFibreGluedSameLineUnit_isCanonical
#print axioms nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneUnit_isCanonical
end HigherReconstruction.D5ActualAffine
end
