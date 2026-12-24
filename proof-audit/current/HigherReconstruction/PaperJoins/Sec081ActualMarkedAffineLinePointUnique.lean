import HROriginalKMMarkedP1TestMap
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! A point of the actual marked line whose affine coordinate is a
ground field scalar is precisely that scalar's actual test point.
This proves uniqueness of the closed node from coordinate reads
on the original marked projective line. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
set_option autoImplicit false

theorem originalActualMarkedLinePointUnique81 (K : Type u) [Field K]
    (a : K) (x : PrimeSpectrum (LineAffineRing K))
    (h : lineX K - MvPolynomial.C a ∈ x.asIdeal) :
    x = (lineTestChart (RingHom.id K) a).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  letI : x.asIdeal.IsPrime := x.isPrime
  let m := Ideal.Quotient.mk x.asIdeal
  let e := lineRead (RingHom.id K) a
  let f := m.comp (MvPolynomial.C : K →+* LineAffineRing K)
  have hx : m (lineX K) = m (MvPolynomial.C a) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have H : m = f.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change m (MvPolynomial.C b) = m (MvPolynomial.C (lineRead (RingHom.id K) a (MvPolynomial.C b)))
      rw [lineRead_C,RingHom.id_apply]
    · intro j
      cases j
      change m (lineX K) = m (MvPolynomial.C (lineRead (RingHom.id K) a (lineX K)))
      rw [lineRead_x]
      exact hx
  have hf : Function.Injective f := f.injective
  apply PrimeSpectrum.ext
  ext v
  change v ∈ x.asIdeal ↔ e v ∈ (⊥ : Ideal K)
  rw [Ideal.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
  have hv := DFunLike.congr_fun H v
  change m v = f (e v) at hv
  rw [hv, ← map_zero f]
  exact hf.eq_iff

#print axioms originalActualMarkedLinePointUnique81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
