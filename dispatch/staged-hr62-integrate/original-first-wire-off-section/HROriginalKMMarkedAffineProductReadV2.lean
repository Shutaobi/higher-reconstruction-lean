import HROriginalKMMarkedP1TestMap
import HROriginalKMSpecHomFromCover

/-! A freely polynomial affine chart over the chosen base; the leg into
each one-variable affine chart reads exactly that variable. Global
sections of an arbitrary test scheme are read by the verified Γ–Spec
formula and transport by the actual Spec map. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme
universe u
variable (R : Type u) [CommRing R] (I : Type)

abbrev markedAffine : Scheme.{u} := Spec (CommRingCat.of (MvPolynomial I R))

def markedAffineToBase : markedAffine R I ⟶ lineBase R :=
  exactSpecMap (MvPolynomial.C : R →+* MvPolynomial I R)

def markedAffineFactorRead (j : I) : LineAffineRing R →+* MvPolynomial I R :=
  lineRead MvPolynomial.C (MvPolynomial.X j)

def markedAffineFactor (j : I) : markedAffine R I ⟶ lineAffine R :=
  exactSpecMap (markedAffineFactorRead R I j)

theorem markedAffineFactor_over_base (j : I) :
    markedAffineFactor R I j ≫ lineAffineToBase R = markedAffineToBase R I :=
  lineTestChart_toBase (MvPolynomial.C : R →+* MvPolynomial I R) (MvPolynomial.X j)

def affineSpecRead {X : Scheme.{u}} {A : Type u} [CommRing A] (f : X ⟶ Spec (CommRingCat.of A)) :
    A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom

theorem affineSpecRead_comp {X : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (f : X ⟶ Spec (CommRingCat.of B)) (a : A →+* B) :
    affineSpecRead (f ≫ exactSpecMap a) = (affineSpecRead f).comp a := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom a)).appTop =
      CommRingCat.ofHom a ≫ ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ f.appTop) := by
    rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun g => g.hom) h

#print axioms markedAffineFactor_over_base
#print axioms affineSpecRead_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
