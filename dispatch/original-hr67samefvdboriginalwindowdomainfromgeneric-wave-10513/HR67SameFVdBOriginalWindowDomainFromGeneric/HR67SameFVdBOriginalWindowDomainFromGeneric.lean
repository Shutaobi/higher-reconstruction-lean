import HigherReconstruction.HR67SameFFiniteReducedClosedFibreBasicOpen
import HigherReconstruction.HR67SameFGenericPointDominates
import D5ActualAtlasFiniteIntersectionRingLocalization
import HROriginalKMPrincipalRingScheme

/-! The actual principal-window section ring is a domain, using only its
reducedness and the literal generic point of the same original dense
birational open. Nonemptiness comes from the chosen point on the
window's own reduced fibre. The open chart of the section ring is the
checked original principal chart; no replacement affine atlas is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsDomain R] [IsLocalRing R]

local instance sameFVdBOriginalWindowChartRing (W : X.Opens) : CommRing (chartRing W) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op W)))

theorem nativeSameFVdBOriginalWindow_domain_of_reduced (f : X ⟶ Spec R)
    {V : X.Opens} {T : (Spec R).Opens} (e : (V : Scheme) ≅ (T : Scheme))
    (hT : Dense T.1) (hV : Dense V.1)
    (i : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let W := nativeActualChartBasicOpen j b
    ∀ (_w : Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f W))),
      _root_.IsReduced (chartRing W) → IsDomain (chartRing W) := by
  dsimp only
  intro w hred
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let W := nativeActualChartBasicOpen j b
  let A : Type u := chartRing W
  letI : _root_.IsReduced A := hred
  let E := nativeActualPrincipalOpenRingIso j W b (nativeActualChartBasicOpen_le j b)
    (nativeActualChartBasicOpen_preimage j b)
  let α := exactSpecRingEquiv E.commRingCatIsoToRingEquiv.symm
  let d := exactPrincipalSpec b
  letI : IsOpenImmersion d := exactPrincipalSpec_open b
  let g : Spec (CommRingCat.of A) ⟶ X := α.hom ≫ d ≫ j
  letI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (α.hom ≫ d ≫ j))
  let q : PrimeSpectrum A := (Spec.map (CommRingCat.ofHom
    (nativeSameFReducedClosedFibreQuotient f W))).base w
  letI : Nontrivial A := q.nontrivial
  let η := nativeSameFGenericFromDenseOpenIso e hT
  let p : Spec (NativeSameFFractionRing R) := ⟨⊥, Ideal.bot_prime⟩
  have meet (a : A) (ha : a ≠ 0) :
      ∃ x : PrimeSpectrum A, x ∈ PrimeSpectrum.basicOpen a ∧ g.base x = η.base p := by
    let B := PrimeSpectrum.basicOpen a
    have hB : Set.Nonempty (B : Set (PrimeSpectrum A)) := by
      by_contra hn
      have h0 : B = ⊥ := by
        apply SetLike.ext
        intro x
        exact ⟨fun h => (hn ⟨x, h⟩).elim, fun h => False.elim h⟩
      exact ha (((PrimeSpectrum.basicOpen_eq_bot_iff a).mp h0).eq_zero)
    let S : X.Opens := ⟨g.base '' B.1, g.isOpenEmbedding.isOpenMap _ B.isOpen⟩
    obtain ⟨x, hx⟩ := hB
    have hS : Set.Nonempty S.1 := ⟨g.base x, x, hx, rfl⟩
    have hp : η.base p ∈ S.1 :=
      nativeSameFGenericFromDenseOpenIso_range_in_open e hT hV S hS ⟨p, rfl⟩
    exact hp
  letI : NoZeroDivisors A := ⟨by
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    obtain ⟨x, hx, hxp⟩ := meet a ha
    obtain ⟨y, hy, hyp⟩ := meet b hb
    have hxy : x = y := g.isOpenEmbedding.injective (hxp.trans hyp.symm)
    have hy' : x ∈ PrimeSpectrum.basicOpen b := hxy.symm ▸ hy
    have hmem : a * b ∈ x.asIdeal := by
      rw [hab]
      exact Ideal.zero_mem _
    rcases x.2.mem_or_mem hmem with h | h
    · exact ((PrimeSpectrum.mem_basicOpen a x).mp hx h).elim
    · exact ((PrimeSpectrum.mem_basicOpen b x).mp hy' h).elim⟩
  exact NoZeroDivisors.to_isDomain A

#print axioms nativeSameFVdBOriginalWindow_domain_of_reduced
end HigherReconstruction.D5ActualAffine
end
