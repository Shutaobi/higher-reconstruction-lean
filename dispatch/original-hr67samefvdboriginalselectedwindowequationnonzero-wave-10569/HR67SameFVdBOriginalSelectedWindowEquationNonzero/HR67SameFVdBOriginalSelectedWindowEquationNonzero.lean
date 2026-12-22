import HigherReconstruction.HR67SameFVdBOriginalPrincipalWindowNonzero

/-! The image of the already selected equation is nonzero on its own
original reduced window. The proof takes the existing genuine point of
the pulled-back basic open; it does not choose a replacement lift z,
assume that the ordinary fibre is reduced, or use any global Cartier
divisor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance sameFVdBSelectedEquationChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFVdBOriginalWindow_selectedQuotient_ne_zero
    (i : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let W := nativeActualChartBasicOpen j b
    let hW := nativeActualChartBasicOpen_le j b
    ∀ (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
         Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base)
      (_w : Spec (nativeSameFVdBLocalReducedChartRing f W)) (z : chartRing W),
      nativeSameFReducedClosedFibreQuotient f W z =
        nativeSameFVdBLocalReducedParameter f i W hW e H →
      nativeSameFReducedClosedFibreQuotient f W z ≠ 0 := by
  dsimp only
  intro H w z hz
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let W := nativeActualChartBasicOpen j b
  let hW := nativeActualChartBasicOpen_le j b
  let B := nativeSameFVdBLocalReducedChartRing f W
  let p := nativeSameFVdBLocalLineProjection f i W hW e H
  let t := nativeSameFVdBLeftLineParameter R
  let ϕ := (Scheme.ΓSpecIso B).hom.hom
  let s := p.appTop.hom t
  obtain ⟨x, hx⟩ := nativeSameFVdBOriginalPrincipalWindow_nonzeroWitness f e i b H w
  have hx' : x ∈ (Spec B).basicOpen s := by
    change x ∈ (Spec B).basicOpen (p.appTop.hom t)
    rw [← Scheme.preimage_basicOpen_top p t]
    exact hx
  have hs : s ≠ 0 := fun h => by
    rw [h, Scheme.basicOpen_zero] at hx'
    exact hx'
  have hi : Function.Injective ϕ :=
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (Scheme.ΓSpecIso B).hom).1
  have ht : ϕ s ≠ 0 := fun h => hs (hi (h.trans (map_zero ϕ).symm))
  intro h0
  have hq :
      nativeSameFReducedClosedFibreQuotient f W z = ϕ s := hz
  exact ht (hq.symm.trans h0)

#print axioms nativeSameFVdBOriginalWindow_selectedQuotient_ne_zero
end HigherReconstruction.D5ActualAffine
end
