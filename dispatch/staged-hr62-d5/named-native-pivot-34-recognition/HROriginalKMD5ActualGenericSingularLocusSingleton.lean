import HROriginalKMD5ActualCompletedTargetRegularLocus
import HROriginalKMActualD5CompletedTargetDiskScalar
import HigherReconstruction.D5GeoDiskFinite

/-! The original generic fibre D(t) of the completed target has
exactly one singular point.  This is a prime-level statement on
the actual target, not on a polynomial family or on K-rational
points.  The existing disk factorization says every nonzero ideal
contains a power of t; hence its only prime away from t is zero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

theorem originalFormalDiskPrime_eq_bot_away_time {K : Type u} [Field K]
    (P : Ideal (Base K)) [P.IsPrime] (ht : PowerSeries.X ∉ P) : P = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  change a = 0
  by_contra h
  exact ht ((show P.IsPrime from inferInstance).mem_of_pow_mem _ (power_mem ha h))

variable {K : Type u} [Field K] [CharZero K] (c : K)

def actualD5TargetAxisGenericPoint : PrimeSpectrum (Local.BaseRing c) :=
  ⟨RingHom.ker (actualD5TargetAxisRead c), RingHom.ker_isPrime (actualD5TargetAxisRead c)⟩

theorem actualD5TargetAxisGenericPoint_away_time :
    originalD5TargetDiskRead c PowerSeries.X ∉ (actualD5TargetAxisGenericPoint c).asIdeal := by
  intro h
  change actualD5TargetAxisRead c (originalD5TargetDiskRead c PowerSeries.X) = 0 at h
  rw [originalD5TargetDiskRead_axis_leftInverse c] at h
  exact PowerSeries.X_ne_zero h

theorem actualD5TargetAxisPrime_eq_of_away_time
    (p : Ideal (Local.BaseRing c)) [p.IsPrime]
    (hAxis : RingHom.ker (actualD5TargetAxisRead c) ≤ p)
    (ht : originalD5TargetDiskRead c PowerSeries.X ∉ p) :
    p = RingHom.ker (actualD5TargetAxisRead c) := by
  let f := actualD5TargetAxisRead c
  let P := Ideal.map f p
  have hf := actualD5TargetAxisRead_surjective c
  letI : P.IsPrime := Ideal.map_isPrime_of_surjective hf hAxis
  have hcomap : Ideal.comap f P = p := by
    change Ideal.comap f (Ideal.map f p) = p
    rw [Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hAxis]
  have ht' : PowerSeries.X ∉ P := by
    intro h
    apply ht
    rw [← hcomap]
    change f (originalD5TargetDiskRead c PowerSeries.X) ∈ P
    exact (originalD5TargetDiskRead_axis_leftInverse c PowerSeries.X).symm ▸ h
  have hbot := originalFormalDiskPrime_eq_bot_away_time P ht'
  exact hcomap.symm.trans ((congrArg (Ideal.comap f) hbot).trans (RingHom.ker_eq_comap_bot f).symm)

theorem actualD5CompletedTarget_genericSingularLocus_eq_singleton
    (jacobian : CharZeroFormalHypersurfaceJacobian_Matsumura_30_4_30_8.{u}) :
    {p : PrimeSpectrum (Local.BaseRing c) |
      p ∈ PrimeSpectrum.basicOpen (actualD5TargetQuotient c (MvPowerSeries.X V.t)) ∧
        ¬ RegularLocalAt p.asIdeal} = {actualD5TargetAxisGenericPoint c} := by
  classical
  ext p
  change (actualD5TargetQuotient c (MvPowerSeries.X V.t) ∉ p.asIdeal ∧
    ¬ RegularLocalAt p.asIdeal) ↔ p = actualD5TargetAxisGenericPoint c
  rw [← originalD5TargetDiskRead_t]
  constructor
  · rintro ⟨ht, hreg⟩
    apply PrimeSpectrum.ext
    apply actualD5TargetAxisPrime_eq_of_away_time c p.asIdeal _ ht
    by_contra h
    exact hreg ((actualD5CompletedTarget_regularLocal_iff_offAxis c jacobian p.asIdeal).mpr h)
  · rintro rfl
    refine ⟨actualD5TargetAxisGenericPoint_away_time c, ?_⟩
    intro hreg
    exact ((actualD5CompletedTarget_regularLocal_iff_offAxis c jacobian
      (actualD5TargetAxisGenericPoint c).asIdeal).mp hreg) le_rfl

#print axioms originalFormalDiskPrime_eq_bot_away_time
#print axioms actualD5TargetAxisGenericPoint_away_time
#print axioms actualD5TargetAxisPrime_eq_of_away_time
#print axioms actualD5CompletedTarget_genericSingularLocus_eq_singleton
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
