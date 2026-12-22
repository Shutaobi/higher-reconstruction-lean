import HROriginalKMNativeSpecPushout
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The affine polynomial product commutes with a *specified* change
of coefficient rings. This explicit CommRingCat universal property
works for any test polynomial or scheme and keeps both projection
maps literal. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPolynomialCoefficientPullback

open HROriginalKMNativeSpecPushout
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (σ : Type u) (k : R →+* S)

private abbrev polyCoeffR := CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial σ R)
private abbrev polyCoeffS := CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial σ S)
private abbrev polyCoeffMap := CommRingCat.ofHom (MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S)

private theorem coefficient_comm :
    CommRingCat.ofHom k ≫ polyCoeffS (S := S) σ =
      polyCoeffR (R := R) σ ≫ polyCoeffMap σ k := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change MvPolynomial.C (k r) = (MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S) (MvPolynomial.C r)
  rw [MvPolynomial.map_C]

private abbrev CoeffCocone := PushoutCocone (CommRingCat.ofHom k) (polyCoeffR (R := R) σ)

private def coeffLift (P : CoeffCocone σ k) : CommRingCat.of (MvPolynomial σ S) ⟶ P.pt :=
  CommRingCat.ofHom (MvPolynomial.eval₂Hom P.inl.hom (fun j : σ => P.inr.hom (MvPolynomial.X j)))

private theorem coeffLift_C (P : CoeffCocone σ k) (s : S) :
    (coeffLift σ k P).hom (MvPolynomial.C s) = P.inl.hom s := by
  change MvPolynomial.eval₂Hom P.inl.hom (fun j : σ => P.inr.hom (MvPolynomial.X j)) (MvPolynomial.C s) = _
  rw [MvPolynomial.eval₂Hom_C]

private theorem coeffLift_X (P : CoeffCocone σ k) (j : σ) :
    (coeffLift σ k P).hom (MvPolynomial.X j) = P.inr.hom (MvPolynomial.X j) := by
  change MvPolynomial.eval₂Hom P.inl.hom (fun j : σ => P.inr.hom (MvPolynomial.X j)) (MvPolynomial.X j) = _
  rw [MvPolynomial.eval₂Hom_X']

private theorem coeffLift_left (P : CoeffCocone σ k) :
    polyCoeffS (S := S) σ ≫ coeffLift σ k P = P.inl := by
  apply CommRingCat.hom_ext
  exact RingHom.ext (coeffLift_C σ k P)

private theorem coeffLift_right (P : CoeffCocone σ k) :
    polyCoeffMap σ k ≫ coeffLift σ k P = P.inr := by
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change (coeffLift σ k P).hom ((MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S) (MvPolynomial.C r)) =
      P.inr.hom (MvPolynomial.C r)
    rw [MvPolynomial.map_C, coeffLift_C]
    exact DFunLike.congr_fun (congrArg (fun z => z.hom) P.condition) r
  · intro j
    change (coeffLift σ k P).hom ((MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S) (MvPolynomial.X j)) =
      P.inr.hom (MvPolynomial.X j)
    rw [MvPolynomial.map_X, coeffLift_X]

private theorem coeffLift_unique (P : CoeffCocone σ k)
    (m : CommRingCat.of (MvPolynomial σ S) ⟶ P.pt)
    (hl : polyCoeffS (S := S) σ ≫ m = P.inl) (hr : polyCoeffMap σ k ≫ m = P.inr) :
    m = coeffLift σ k P := by
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro s
    change m.hom (MvPolynomial.C s) = (coeffLift σ k P).hom (MvPolynomial.C s)
    rw [coeffLift_C]
    exact DFunLike.congr_fun (congrArg (fun z => z.hom) hl) s
  · intro j
    have h := DFunLike.congr_fun (congrArg (fun z => z.hom) hr) (MvPolynomial.X j)
    change m.hom ((MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S) (MvPolynomial.X j)) =
      P.inr.hom (MvPolynomial.X j) at h
    rw [MvPolynomial.map_X] at h
    exact h.trans (coeffLift_X σ k P j).symm

theorem nativePolynomialCoefficient_ring_pushout :
    IsPushout (CommRingCat.ofHom k) (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial σ R))
      (CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial σ S))
      (CommRingCat.ofHom (MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S)) :=
  ⟨⟨coefficient_comm σ k⟩, ⟨PushoutCocone.IsColimit.mk (coefficient_comm σ k)
    (coeffLift σ k) (coeffLift_left σ k) (coeffLift_right σ k) (coeffLift_unique σ k)⟩⟩

theorem nativePolynomialCoefficient_pullback :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map k : MvPolynomial σ R →+* MvPolynomial σ S)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial σ S)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial σ R)))
      (Spec.map (CommRingCat.ofHom k)) :=
  nativeSpec_of_ring_pushout (nativePolynomialCoefficient_ring_pushout σ k)

#print axioms nativePolynomialCoefficient_ring_pushout
#print axioms nativePolynomialCoefficient_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPolynomialCoefficientPullback
