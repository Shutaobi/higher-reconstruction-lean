import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedIsoNamedReduction
import HROriginalKMMarkedP1Native

/-! Apply the article's one-component projective-line identification
of the same reduced fibre. The base is the literal R/maximalIdeal R,
and the target is the native marked P¹ with its actual lineToBase.
The comparison to the given canonical reduction is not assumed. -/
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

def nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso :
    nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R) :=
  (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).trans a

theorem nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso_overResidue
    (ha : a.hom ≫ lineToBase (NativeSameFClosedResidueRing R) = j ≫ nativeSameFOriginalClosedFibre_toResidue f) :
    (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).hom ≫
        lineToBase (NativeSameFClosedResidueRing R) =
      nativeSameFOriginalReducedClosedFibreGluedToResidue f := by
  let e := nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj
  let p := lineToBase (NativeSameFClosedResidueRing R)
  change (e.hom ≫ a.hom) ≫ p = nativeSameFOriginalReducedClosedFibreGluedToResidue f
  calc
    _ = e.hom ≫ (a.hom ≫ p) := Category.assoc _ _ _
    _ = e.hom ≫ (j ≫ nativeSameFOriginalClosedFibre_toResidue f) := congrArg (fun k => e.hom ≫ k) ha
    _ = _ := nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overResidue f C j hC hj

#print axioms nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso_overResidue
end HigherReconstruction.D5ActualAffine
end
