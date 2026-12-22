import HigherReconstruction.HR67SameFNativeFiniteGammaAffineCover
import HigherReconstruction.HR67SameFOriginalClosedFibreChartCartesian
import HROriginalKMNativeBaseChangeAtlasCartesian

/-! The ordinary closed fibre of the same original f. The old cover
is the normalized copy of X.affineCover.finiteSubcover. Each local
square is the actual quotient by the extended maximal ideal, and
the certified native gluing constructs the global pullback and charts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u

abbrev nativeSameFOriginalClosedPoint (R : CommRingCat.{u}) [IsLocalRing R] :
    Spec (CommRingCat.of (NativeSameFClosedResidueRing R)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFClosedFibreAtlasChartCommRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

def nativeSameFOriginalClosedFibreAtlasData :
    ChartData (nativeSameFFiniteGammaAffineCover X) f (nativeSameFOriginalClosedPoint R) where
  chart := fun a =>
    Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f (nativeSameFFiniteAffineOpen X a)))
  old := fun a => Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f (nativeSameFFiniteAffineOpen X a))))
  scalar := fun a => Spec.map (CommRingCat.ofHom
    (nativeSameFClosedFibreChartResidueRead f (nativeSameFFiniteAffineOpen X a)))
  localCartesian := fun a =>
    nativeSameFClosedFibreChart_isPullback f (nativeSameFFiniteAffineOpen X a)
      (nativeSameFFiniteAffineRangeIso X a)

abbrev nativeSameFOriginalClosedFibre : Scheme.{u} :=
  nativeBaseChanged (nativeSameFOriginalClosedFibreAtlasData f)

abbrev nativeSameFOriginalClosedFibre_toX : nativeSameFOriginalClosedFibre f ⟶ X :=
  nativeBaseChangeToOld (nativeSameFOriginalClosedFibreAtlasData f)

abbrev nativeSameFOriginalClosedFibre_toResidue :
    nativeSameFOriginalClosedFibre f ⟶ Spec (CommRingCat.of (NativeSameFClosedResidueRing R)) :=
  nativeBaseChangeToBase (nativeSameFOriginalClosedFibreAtlasData f)

theorem nativeSameFOriginalClosedFibre_isPullback :
    IsPullback (nativeSameFOriginalClosedFibre_toX f) (nativeSameFOriginalClosedFibre_toResidue f)
      f (nativeSameFOriginalClosedPoint R) :=
  nativeBaseChange_isPullback (nativeSameFOriginalClosedFibreAtlasData f)

def nativeSameFOriginalClosedFibreOpenCover :
    Scheme.OpenCover.{0} (nativeSameFOriginalClosedFibre f) :=
  nativeBaseChangeOpenCover (nativeSameFOriginalClosedFibreAtlasData f)

#print axioms nativeSameFOriginalClosedFibreAtlasData
#print axioms nativeSameFOriginalClosedFibre_isPullback
#print axioms nativeSameFOriginalClosedFibreOpenCover
end HigherReconstruction.D5ActualAffine
end
