import HROriginalKMD5ActualRelativeJacobianSpecialFinite
import Mathlib.RingTheory.Spectrum.Prime.Defs

/-! Every prime of the actual special fibre of the relative Jacobian
schematic locus is its original origin. Use the exact nilradical in
the whole relative Jacobian ring, the actual disk quotient, and the
original element t; no rational-point or reduced-fibre substitution. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def actualD5RelativeJacobianSpecialOriginRead :
    OriginalD5RelativeJacobianSpecial c →+* K := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  let f := (PowerSeries.constantCoeff : Base K →+* K).comp
    (actualD5RelativeJacobianDiskRead c).toRingHom
  have h : actualD5RelativeJacobianSpecialIdeal c ≤ RingHom.ker f := by
    change Ideal.span {algebraMap (Base K) (OriginalD5RelativeJacobianRing c) PowerSeries.X} ≤ _
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change PowerSeries.constantCoeff
      (actualD5RelativeJacobianDiskRead c (algebraMap (Base K) (OriginalD5RelativeJacobianRing c)
        PowerSeries.X)) = 0
    rw [(actualD5RelativeJacobianDiskRead c).commutes]
    change PowerSeries.constantCoeff (PowerSeries.X : Base K) = 0
    exact PowerSeries.constantCoeff_X
  exact Ideal.Quotient.lift _ f (fun x hx => h hx)

theorem actualD5RelativeJacobianSpecialOriginRead_mk (a : OriginalD5RelativeJacobianRing c) :
    actualD5RelativeJacobianSpecialOriginRead c
      (Ideal.Quotient.mk (actualD5RelativeJacobianSpecialIdeal c) a) =
      PowerSeries.constantCoeff (actualD5RelativeJacobianDiskRead c a) := rfl

theorem actualD5RelativeJacobianSpecial_prime_eq_origin
    (p : Ideal (OriginalD5RelativeJacobianSpecial c)) [p.IsPrime] :
    p = RingHom.ker (actualD5RelativeJacobianSpecialOriginRead c) := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  let q := Ideal.Quotient.mk (actualD5RelativeJacobianSpecialIdeal c)
  let f := (actualD5RelativeJacobianDiskRead c).toRingHom
  let p₀ := Ideal.comap q p
  let P := Ideal.map f p₀
  letI h₀ : p₀.IsPrime := Ideal.comap_isPrime q p
  have hnil : RingHom.ker f ≤ p₀ := by
    change RingHom.ker (actualD5RelativeJacobianDiskRead c).toRingHom ≤ p₀
    rw [actualD5RelativeJacobianDiskRead_ker_nilradical c]
    exact (Ideal.radical_mono (show (⊥ : Ideal (OriginalD5RelativeJacobianRing c)) ≤ p₀ from bot_le)).trans
      h₀.radical.le
  have hf : Function.Surjective f := actualD5RelativeJacobianDiskRead_surjective c
  have hP : P.IsPrime := Ideal.map_isPrime_of_surjective hf hnil
  have hcomap : Ideal.comap f P = p₀ := by
    change Ideal.comap f (Ideal.map f p₀) = p₀
    rw [Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hnil]
  have ht : algebraMap (Base K) (OriginalD5RelativeJacobianRing c) PowerSeries.X ∈ p₀ := by
    change actualD5RelativeJacobianSpecialDiskRead c PowerSeries.X ∈ p
    rw [actualD5RelativeJacobianSpecialDiskRead_t]
    exact p.zero_mem
  have htP : PowerSeries.X ∈ P := by
    have h := Ideal.mem_map_of_mem f ht
    change actualD5RelativeJacobianDiskRead c
      (algebraMap (Base K) (OriginalD5RelativeJacobianRing c) PowerSeries.X) ∈ P at h
    rwa [(actualD5RelativeJacobianDiskRead c).commutes] at h
  let ps : Base K →+* K := PowerSeries.constantCoeff
  have hps : Function.Surjective ps := fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩
  have hmax : RingHom.ker ps = IsLocalRing.maximalIdeal (Base K) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ps hps)
  have hP_eq : P = RingHom.ker ps := by
    apply le_antisymm
    · rw [hmax]
      exact IsLocalRing.le_maximalIdeal hP.ne_top
    · intro a ha
      change PowerSeries.constantCoeff a = 0 at ha
      obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.mpr ha
      rw [hb, mul_comm]
      exact P.mul_mem_left b htP
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  calc
    _ = Ideal.comap f P := hcomap.symm
    _ = Ideal.comap f (RingHom.ker ps) := congrArg (Ideal.comap f) hP_eq
    _ = Ideal.comap q (RingHom.ker (actualD5RelativeJacobianSpecialOriginRead c)) := by
      ext a
      change ps (f a) = 0 ↔ actualD5RelativeJacobianSpecialOriginRead c (q a) = 0
      rw [actualD5RelativeJacobianSpecialOriginRead_mk]
      rfl

theorem actualD5RelativeJacobianSpecial_spectrum_point
    (p : PrimeSpectrum (OriginalD5RelativeJacobianSpecial c)) :
    p = ⟨RingHom.ker (actualD5RelativeJacobianSpecialOriginRead c),
      RingHom.ker_isPrime (actualD5RelativeJacobianSpecialOriginRead c)⟩ :=
  PrimeSpectrum.ext (actualD5RelativeJacobianSpecial_prime_eq_origin c p.asIdeal)

#print axioms actualD5RelativeJacobianSpecialOriginRead_mk
#print axioms actualD5RelativeJacobianSpecial_prime_eq_origin
#print axioms actualD5RelativeJacobianSpecial_spectrum_point
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
