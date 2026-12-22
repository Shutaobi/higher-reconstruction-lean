import D5ActualClosedOriginPointLift

/-! Use the abstract bundled chart ring before elaborating its ring
morphism, rather than re-synthesizing the very large concrete tensor
chart type in the caller. This is the same already proved prime lift. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HROriginalKMPrincipalRingScheme
universe u
variable {A F : Type u} [CommRing A] [Field F] {E : CommRingCat.{u}}
variable {X Y : Scheme.{u}} {π : X ⟶ Spec (CommRingCat.of A)}
variable {f : Y ⟶ X} {b : Y ⟶ Spec (CommRingCat.of F)}
variable {j : Spec E ⟶ X}

theorem actualPullback_closedOriginPointLift_bundled (p : CommRingCat.of A ⟶ E)
    (q : A →+* F) (s : F →+* A) (hs : Function.RightInverse s q)
    (hj : j ≫ π = Spec.map p) (hPB : IsPullback f b π (exactSpecMap q))
    (x : Spec E) (hx : (Spec.map p).base x ∈ Set.range (exactSpecMap q).base) :
    ∃ y : Y, f.base y = j.base x :=
  actualPullback_closedOriginPointLift (E := E) (p := p.hom) q s hs hj hPB x hx

#print axioms actualPullback_closedOriginPointLift_bundled
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
