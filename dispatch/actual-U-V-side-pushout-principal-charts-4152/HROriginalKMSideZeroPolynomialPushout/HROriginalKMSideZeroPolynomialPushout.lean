import D5GeoKMWireSideBaseChange

/-! If the actual four coefficients of a wire side vanish under a
specified coefficient map, the true base-changed one-variable chart
is the ordinary polynomial line. Both legs retain their exact reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.WireSideBaseChange
open CategoryTheory CategoryTheory.Limits
open Polynomial (C X)
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (d : Side R) (f : R →+* S)

structure SideCoefficientsZero : Prop where
  a : f d.a = 0
  b : f d.b = 0
  c : f d.c = 0
  e : f d.e = 0

private theorem sideZero_relA (h : SideCoefficientsZero d f) :
    (C.comp f) d.a - (X : Polynomial S) * (C.comp f) d.b = 0 := by
  simp only [RingHom.comp_apply, h.a, h.b, map_zero, mul_zero, sub_zero]

private theorem sideZero_relD (h : SideCoefficientsZero d f) :
    (X : Polynomial S) * (C.comp f) d.c + (C.comp f) d.e = 0 := by
  simp only [RingHom.comp_apply, h.c, h.e, map_zero, mul_zero, add_zero]

def sideZeroPolynomial (h : SideCoefficientsZero d f) : Chart d →+* Polynomial S :=
  sideLift d (C.comp f) X (sideZero_relA d f h) (sideZero_relD d f h)

theorem sideZeroPolynomial_C (h : SideCoefficientsZero d f) (r : R) :
    sideZeroPolynomial d f h (sideBase d r) = C (f r) :=
  sideLift_C d _ _ _ _ r

theorem sideZeroPolynomial_X (h : SideCoefficientsZero d f) :
    sideZeroPolynomial d f h (coord d) = X :=
  sideLift_X d _ _ _ _

theorem sideZeroPolynomial_isPushout (h : SideCoefficientsZero d f) :
    IsPushout (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (sideZeroPolynomial d f h)) (CommRingCat.ofHom (C : S →+* Polynomial S)) := by
  have w : CommRingCat.ofHom (sideBase d) ≫ CommRingCat.ofHom (sideZeroPolynomial d f h) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (C : S →+* Polynomial S) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (sideZeroPolynomial_C d f h)
  let desc (t : PushoutCocone (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)) :
      Polynomial S →+* t.pt := Polynomial.eval₂RingHom t.inr.hom (t.inl.hom (coord d))
  have descC (t) (x : S) : desc t (C x) = t.inr.hom x := by
    simp only [desc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have descX (t) : desc t X = t.inl.hom (coord d) := by
    simp only [desc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun t => CommRingCat.ofHom (desc t)) ?_ ?_ ?_⟩⟩
  · intro t
    apply CommRingCat.hom_ext
    apply side_hom_ext d
    · intro r
      change desc t (sideZeroPolynomial d f h (sideBase d r)) = t.inl.hom (sideBase d r)
      rw [sideZeroPolynomial_C, descC]
      exact (congrArg (fun k : CommRingCat.of R ⟶ t.pt => k.hom r) t.condition).symm
    · change desc t (sideZeroPolynomial d f h (coord d)) = t.inl.hom (coord d)
      rw [sideZeroPolynomial_X, descX]
  · intro t
    apply CommRingCat.hom_ext
    exact RingHom.ext (descC t)
  · intro t m eleft eright
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro s
      change m.hom (C s) = desc t (C s)
      rw [descC]
      exact congrArg (fun k : CommRingCat.of S ⟶ t.pt => k.hom s) eright
    · change m.hom X = desc t X
      rw [descX]
      have hx := congrArg (fun k : CommRingCat.of (Chart d) ⟶ t.pt => k.hom (coord d)) eleft
      change m.hom (sideZeroPolynomial d f h (coord d)) = _ at hx
      rwa [sideZeroPolynomial_X] at hx

#print axioms sideZeroPolynomial_C
#print axioms sideZeroPolynomial_X
#print axioms sideZeroPolynomial_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.WireSideBaseChange
