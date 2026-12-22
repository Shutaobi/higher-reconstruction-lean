import HigherReconstruction.HR67SameFVdBOriginalCartierWindowReducedCut
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The ordinary and reduced restrictions of the same selected
equation have exactly the same support on the original affine
window. The reduced support is read along the literal two-arrow
composite of 10475. This is equality of underlying point sets,
not equality of the ordinary- and reduced-fibre quotient rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens)

local instance sameFPointCutSupportChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFCartierWindow_ordinaryCut_support_eq_reduced (z : chartRing W) :
    Set.range (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W ⊔
        nativeSameFCartierWindowCutIdeal W z)))).base =
      Set.range ((Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)))) ≫
        Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreQuotient f W))).base := by
  let A : Type u := chartRing W
  let B := NativeSameFReducedClosedFibreChartRing f W
  let I : Ideal A := nativeSameFClosedFibreChartIdeal f W
  let J : Ideal A := nativeSameFCartierWindowCutIdeal W z
  let K : Ideal B := nativeSameFCartierWindowReducedCutIdeal f W z
  let q : A →+* B := nativeSameFReducedClosedFibreQuotient f W
  let t := Ideal.Quotient.mk (I ⊔ J)
  let r := (Ideal.Quotient.mk K).comp q
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective.comp hq
  have hK : K = J.map q := by
    change Ideal.span ({q z} : Set B) = (Ideal.span ({z} : Set A)).map q
    rw [Ideal.map_span, Set.image_singleton]
  have hkerq : RingHom.ker q = I.radical := Ideal.mk_ker
  have hkerr : RingHom.ker r = I.radical ⊔ J := by
    calc
      RingHom.ker r = Ideal.comap q K := by
        ext x
        change Ideal.Quotient.mk K (q x) = 0 ↔ q x ∈ K
        exact Ideal.Quotient.eq_zero_iff_mem
      _ = Ideal.comap q (J.map q) := congrArg (Ideal.comap q) hK
      _ = J ⊔ Ideal.comap q ⊥ := Ideal.comap_map_of_surjective q hq J
      _ = I.radical ⊔ J := by
        change J ⊔ RingHom.ker q = I.radical ⊔ J
        rw [hkerq, sup_comm]
  have hSpec : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫
      Spec.map (CommRingCat.ofHom q) = Spec.map (CommRingCat.ofHom r) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Set.range (Spec.map (CommRingCat.ofHom t)).base =
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫
      Spec.map (CommRingCat.ofHom q)).base
  rw [hSpec]
  change Set.range (PrimeSpectrum.comap t) = Set.range (PrimeSpectrum.comap r)
  have ht : Function.Surjective t := Ideal.Quotient.mk_surjective
  have hT : Set.range (PrimeSpectrum.comap t) = PrimeSpectrum.zeroLocus (RingHom.ker t) :=
    PrimeSpectrum.range_comap_of_surjective _ t ht
  have hR : Set.range (PrimeSpectrum.comap r) = PrimeSpectrum.zeroLocus (RingHom.ker r) :=
    PrimeSpectrum.range_comap_of_surjective _ r hr
  have hkert : RingHom.ker t = I ⊔ J := Ideal.mk_ker
  rw [hT, hR, hkert, hkerr]
  ext x
  change (I ⊔ J ≤ x.asIdeal) ↔ (I.radical ⊔ J ≤ x.asIdeal)
  constructor
  · intro h
    apply sup_le _ (le_sup_right.trans h)
    intro u hu
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hu
    have hI : I ≤ x.asIdeal := le_sup_left.trans h
    exact x.2.mem_of_pow_mem n (hI hn)
  · intro h
    exact (sup_le_sup_right Ideal.le_radical J).trans h

#print axioms nativeSameFCartierWindow_ordinaryCut_support_eq_reduced
end HigherReconstruction.D5ActualAffine
end
