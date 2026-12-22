import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedNamedReductionUnit
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedSameVdBLine

/-! On the same original f and the same Van den Bergh quotient line,
combine the given ordinary restriction to the named reduction with
its constructed canonical unit along the reduced-fibre comparison.
The degree-one line and its geometric identification remain the
specified inputs. The resulting Hom correspondence is natural into
each actual module direct image on the original glued reduction. -/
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
  {L : X.Modules} {LC : C.Modules}
  (η : NativeActualRelativeSectionUnit (j ≫ nativeSameFOriginalClosedFibre_toX f) L LC)
  (Oone : (markedP1 (NativeSameFClosedResidueRing R)).Modules)
  (uOne : LC ≅ nativeActualModuleDirectImage a.inv Oone)

def nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit :
    NativeActualRelativeSectionUnit (nativeSameFOriginalReducedClosedFibreGluedToX f) L
      (nativeActualModuleDirectImage
        (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).inv Oone) :=
  nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneUnit f C j hC hj a η
    (nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit f C j hC hj LC) Oone uOne

theorem nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit_isCanonical
    (hη : η.IsCanonicalPullbackUnit) :
    (nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit f C j hC hj a η Oone uOne).IsCanonicalPullbackUnit :=
  nativeSameFOriginalReducedClosedFibreGluedSameDegreeOneUnit_isCanonical f C j hC hj a η
    (nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit f C j hC hj LC) hη
    (nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit_isCanonical f C j hC hj LC) Oone uOne

def nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneAdjunction
    (hη : η.IsCanonicalPullbackUnit) (P : (nativeSameFOriginalReducedClosedFibreGlued f).Modules) :
    (nativeActualModuleDirectImage
        (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).inv Oone ⟶ P) ≃
      (L ⟶ nativeActualModuleDirectImage (nativeSameFOriginalReducedClosedFibreGluedToX f) P) :=
  (Equiv.ofBijective
    (fun v => (nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit f C j hC hj a η Oone uOne).postcompose v)
    (nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit_isCanonical f C j hC hj a η Oone uOne hη P)).trans
      actualDirectImageHomEquiv

theorem nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneAdjunction_naturality
    (hη : η.IsCanonicalPullbackUnit) {P Q : (nativeSameFOriginalReducedClosedFibreGlued f).Modules}
    (v : nativeActualModuleDirectImage
        (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).inv Oone ⟶ P)
    (w : P ⟶ Q) :
    nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneAdjunction f C j hC hj a η Oone uOne hη Q (v ≫ w) =
      nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneAdjunction f C j hC hj a η Oone uOne hη P v ≫
        nativeSameFActualModuleDirectImageMap (nativeSameFOriginalReducedClosedFibreGluedToX f) w := by
  let i := nativeSameFOriginalReducedClosedFibreGluedToX f
  let ξ := nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit f C j hC hj a η Oone uOne
  change (ξ.postcompose (v ≫ w)).toDirectImageHom =
    (ξ.postcompose v).toDirectImageHom ≫ nativeSameFActualModuleDirectImageMap i w
  calc
    _ = ((ξ.postcompose v).postcompose w).toDirectImageHom :=
      congrArg (fun ζ : NativeActualRelativeSectionUnit i L Q => ζ.toDirectImageHom)
        (ξ.postcompose_comp v w)
    _ = _ := nativeSameFActualToDirectImageHom_postcompose (ξ.postcompose v) w

#print axioms nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneUnit_isCanonical
#print axioms nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneAdjunction
#print axioms nativeSameFOriginalReducedClosedFibreGluedVdBDegreeOneAdjunction_naturality
end HigherReconstruction.D5ActualAffine
end
