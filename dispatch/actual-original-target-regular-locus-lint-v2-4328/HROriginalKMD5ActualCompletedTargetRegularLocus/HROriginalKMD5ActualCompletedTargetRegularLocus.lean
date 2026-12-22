import HROriginalKMActualCompletedTargetJacobianAxis
import HROriginalKMRegularRingSemantics
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The actual reduced singular locus, not just the formal
Jacobian zero scheme.  The named standard input is the
characteristic-zero formal power-series Jacobian criterion
(Matsumura, Commutative Ring Theory, Theorems 30.4 and 30.8; cf.
Aschenbrenner–Schoutens, 5.36).  A nonzero single equation has
codimension one, so its minors are the four literal partials.
The partials here are the original coefficientwise formal
derivatives, not derivatives of a polynomial approximation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def formalAbsoluteHypersurfaceJacobian {K : Type u} [Field K] (f : S K) : Ideal (S K) :=
  Ideal.span {f, deriv V.x f, deriv V.y f, deriv V.z f, deriv V.t f}

def CharZeroFormalHypersurfaceJacobian_Matsumura_30_4_30_8 : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f : S K), f ≠ 0 →
    ∀ (p : Ideal (S K ⧸ Ideal.span {f})) [p.IsPrime],
      RegularLocalAt p ↔ ¬ (Ideal.map (Ideal.Quotient.mk (Ideal.span {f}))
        (formalAbsoluteHypersurfaceJacobian f) ≤ p)

variable {K : Type u} [Field K] [CharZero K] (c : K)

omit [CharZero K] in
private theorem originalD5AbsoluteJacobian_eq :
    formalAbsoluteHypersurfaceJacobian (H_c c) = Section.absolute c := by
  unfold formalAbsoluteHypersurfaceJacobian Section.absolute Section.relative
  rw [← Ideal.span_union]
  congr 1
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  tauto

theorem actualD5TargetJacobian_le_prime_iff_axis
    (p : Ideal (Local.BaseRing c)) [p.IsPrime] :
    actualD5TargetAbsoluteJacobian c ≤ p ↔ RingHom.ker (actualD5TargetAxisRead c) ≤ p := by
  rw [← actualD5TargetAbsoluteJacobian_radical]
  constructor
  · intro h
    simpa only [Ideal.IsPrime.radical (show p.IsPrime from inferInstance)] using Ideal.radical_mono h
  · exact le_trans Ideal.le_radical

theorem actualD5CompletedTarget_regularLocal_iff_offAxis
    (jacobian : CharZeroFormalHypersurfaceJacobian_Matsumura_30_4_30_8.{u})
    (p : Ideal (Local.BaseRing c)) [p.IsPrime] :
    RegularLocalAt p ↔ ¬ (RingHom.ker (actualD5TargetAxisRead c) ≤ p) := by
  have h := jacobian K (H_c c) (Local.H_nonzero c) p
  change RegularLocalAt p ↔ ¬ (Ideal.map (actualD5TargetQuotient c)
    (formalAbsoluteHypersurfaceJacobian (H_c c)) ≤ p) at h
  rw [originalD5AbsoluteJacobian_eq] at h
  exact h.trans (not_congr (actualD5TargetJacobian_le_prime_iff_axis c p))

theorem actualD5CompletedTarget_singularLocus_eq_axis
    (jacobian : CharZeroFormalHypersurfaceJacobian_Matsumura_30_4_30_8.{u}) :
    {p : PrimeSpectrum (Local.BaseRing c) | ¬ RegularLocalAt p.asIdeal} =
      PrimeSpectrum.zeroLocus (RingHom.ker (actualD5TargetAxisRead c) : Set (Local.BaseRing c)) := by
  classical
  ext p
  change (¬ RegularLocalAt p.asIdeal) ↔ RingHom.ker (actualD5TargetAxisRead c) ≤ p.asIdeal
  simp only [actualD5CompletedTarget_regularLocal_iff_offAxis c jacobian, not_not]

#print axioms actualD5TargetJacobian_le_prime_iff_axis
#print axioms actualD5CompletedTarget_regularLocal_iff_offAxis
#print axioms actualD5CompletedTarget_singularLocus_eq_axis
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
