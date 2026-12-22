import HROriginalKMMarkedAffineProductRead

/-! The actual affine chart represents the simultaneous five (or any
indexed family of) one-variable affine test maps over the same base.
This works for arbitrary scheme test sources via the verified
schemeMapToSpec, not just affine test sources or underlying points. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme
open HROriginalKMSpecHomBySections HROriginalKMSpecHomFromCover
universe u
variable {R : Type u} [CommRing R] {I : Type} {X : Scheme.{u}}

def markedAffineLiftRead (p : X ⟶ lineBase R) (f : I → (X ⟶ lineAffine R)) :
    MvPolynomial I R →+* Γ(X, ⊤) :=
  MvPolynomial.eval₂Hom (affineSpecRead p) (fun j => affineSpecRead (f j) (lineX R))

def markedAffineLift (p : X ⟶ lineBase R) (f : I → (X ⟶ lineAffine R)) : X ⟶ markedAffine R I :=
  schemeMapToSpec X (CommRingCat.ofHom (markedAffineLiftRead p f))

theorem markedAffineLift_read (p : X ⟶ lineBase R) (f : I → (X ⟶ lineAffine R)) :
    affineSpecRead (markedAffineLift p f) = markedAffineLiftRead p f :=
  congrArg (fun g => g.hom) (schemeMapToSpec_reads X (CommRingCat.ofHom (markedAffineLiftRead p f)))

theorem markedAffineLift_base (p : X ⟶ lineBase R) (f : I → (X ⟶ lineAffine R)) :
    markedAffineLift p f ≫ markedAffineToBase R I = p := by
  apply affineTarget_coordinate_ext
  apply CommRingCat.hom_ext
  change affineSpecRead (markedAffineLift p f ≫ exactSpecMap (MvPolynomial.C : R →+* MvPolynomial I R)) =
    affineSpecRead p
  rw [affineSpecRead_comp, markedAffineLift_read]
  apply RingHom.ext
  intro t
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem markedAffineLift_factor (p : X ⟶ lineBase R) (f : I → (X ⟶ lineAffine R))
    (over : ∀ j, f j ≫ lineAffineToBase R = p) (j : I) :
    markedAffineLift p f ≫ markedAffineFactor R I j = f j := by
  apply affineTarget_coordinate_ext
  apply CommRingCat.hom_ext
  change affineSpecRead (markedAffineLift p f ≫ exactSpecMap (markedAffineFactorRead R I j)) = affineSpecRead (f j)
  rw [affineSpecRead_comp, markedAffineLift_read]
  apply MvPolynomial.ringHom_ext
  · intro t
    have ht := congrArg (fun q : X ⟶ lineBase R => affineSpecRead q) (over j)
    change affineSpecRead (f j ≫ exactSpecMap (MvPolynomial.C : R →+* LineAffineRing R)) = _ at ht
    rw [affineSpecRead_comp] at ht
    change markedAffineLiftRead p f (lineRead MvPolynomial.C (MvPolynomial.X j) (MvPolynomial.C t)) =
      affineSpecRead (f j) (MvPolynomial.C t)
    rw [lineRead_C]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans (DFunLike.congr_fun ht t).symm
  · intro t
    cases t
    change markedAffineLiftRead p f (lineRead MvPolynomial.C (MvPolynomial.X j) (lineX R)) =
      affineSpecRead (f j) (lineX R)
    rw [lineRead_x]
    exact MvPolynomial.eval₂Hom_X' _ _ _

theorem markedAffine_hom_ext (a b : X ⟶ markedAffine R I)
    (hBase : a ≫ markedAffineToBase R I = b ≫ markedAffineToBase R I)
    (hFactors : ∀ j, a ≫ markedAffineFactor R I j = b ≫ markedAffineFactor R I j) :
    a = b := by
  apply affineTarget_coordinate_ext
  apply CommRingCat.hom_ext
  change affineSpecRead a = affineSpecRead b
  apply MvPolynomial.ringHom_ext
  · intro t
    have ht := congrArg (fun q : X ⟶ lineBase R => affineSpecRead q) hBase
    change affineSpecRead (a ≫ exactSpecMap (MvPolynomial.C : R →+* MvPolynomial I R)) =
      affineSpecRead (b ≫ exactSpecMap (MvPolynomial.C : R →+* MvPolynomial I R)) at ht
    rw [affineSpecRead_comp, affineSpecRead_comp] at ht
    exact DFunLike.congr_fun ht t
  · intro j
    have ht := congrArg (fun q : X ⟶ lineAffine R => affineSpecRead q) (hFactors j)
    change affineSpecRead (a ≫ exactSpecMap (markedAffineFactorRead R I j)) =
      affineSpecRead (b ≫ exactSpecMap (markedAffineFactorRead R I j)) at ht
    rw [affineSpecRead_comp, affineSpecRead_comp] at ht
    have e := DFunLike.congr_fun ht (lineX R)
    change affineSpecRead a (lineRead MvPolynomial.C (MvPolynomial.X j) (lineX R)) =
      affineSpecRead b (lineRead MvPolynomial.C (MvPolynomial.X j) (lineX R)) at e
    rw [lineRead_x] at e
    exact e

#print axioms markedAffineLift_read
#print axioms markedAffineLift_base
#print axioms markedAffineLift_factor
#print axioms markedAffine_hom_ext

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
