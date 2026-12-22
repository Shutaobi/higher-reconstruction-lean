import HigherReconstruction.D5GeoPush
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! In the exact completed ring, the two original Hartogs cuts
cover precisely the complement of the singular section, also
read as the complement of the genuine relative Jacobian support.
This is a prime-ideal statement, not a claim about the resolution
map on those cuts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def nativeActualCompletedRelativeJacobian : Ideal (Local.BaseRing c) :=
  Ideal.map (Ideal.Quotient.mk (Local.equation c)) (Section.relative c)

theorem nativeActualCompletedSection_mem_iff_pair
    (p : PrimeSpectrum (Local.BaseRing c)) :
    RingHom.ker (Local.readSection c) ≤ p.asIdeal ↔
      Local.dy c ∈ p.asIdeal ∧ Local.dz c ∈ p.asIdeal := by
  constructor
  · intro h
    exact ⟨h (Local.read_y c), h (Local.read_z c)⟩
  · intro h
    let q : S K →+* Local.BaseRing c := Ideal.Quotient.mk (Local.equation c)
    letI : p.asIdeal.IsPrime := p.isPrime
    let P : Ideal (S K) := p.asIdeal.comap q
    have hPrime : P.IsPrime := inferInstanceAs (p.asIdeal.comap q).IsPrime
    have both : Local.twoEquations c ≤ P := by
      unfold Local.twoEquations Height.addOne
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Local.equation, Ideal.span_singleton_le_iff_mem]
        change q (H_c c) ∈ p.asIdeal
        have kill : q (H_c c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        rw [kill]
        exact p.asIdeal.zero_mem
      · rw [Ideal.span_singleton_le_iff_mem]
        exact h.1
      · rw [Ideal.span_singleton_le_iff_mem]
        exact h.2
    have sectionIn : RingHom.ker (singSection c) ≤ P := by
      rw [← Local.two_radical]
      exact hPrime.radical_le_iff.mpr both
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact sectionIn (show y ∈ RingHom.ker (singSection c) from hx)

theorem nativeActualCompletedJacobian_mem_iff_section
    (p : PrimeSpectrum (Local.BaseRing c)) :
    nativeActualCompletedRelativeJacobian c ≤ p.asIdeal ↔
      RingHom.ker (Local.readSection c) ≤ p.asIdeal := by
  let q : S K →+* Local.BaseRing c := Ideal.Quotient.mk (Local.equation c)
  letI : p.asIdeal.IsPrime := p.isPrime
  let P : Ideal (S K) := p.asIdeal.comap q
  have hPrime : P.IsPrime := inferInstanceAs (p.asIdeal.comap q).IsPrime
  have hrel : Section.relative c ≤ P ↔ RingHom.ker (singSection c) ≤ P := by
    rw [← (Section.common_radical c).1]
    exact hPrime.radical_le_iff.symm
  change Ideal.map q (Section.relative c) ≤ p.asIdeal ↔ _
  rw [Ideal.map_le_iff_le_comap]
  apply hrel.trans
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact h (show y ∈ RingHom.ker (singSection c) from hx)
  · intro h y hy
    exact h (show q y ∈ RingHom.ker (Local.readSection c) from hy)

theorem nativeActualCompleted_offSection_iff_not_relativeJacobian
    (p : PrimeSpectrum (Local.BaseRing c)) :
    (Local.dy c ∉ p.asIdeal ∨ Local.dz c ∉ p.asIdeal) ↔
      ¬ nativeActualCompletedRelativeJacobian c ≤ p.asIdeal := by
  rw [nativeActualCompletedJacobian_mem_iff_section, nativeActualCompletedSection_mem_iff_pair]
  classical
  exact not_and_or.symm

#print axioms nativeActualCompletedRelativeJacobian
#print axioms nativeActualCompletedSection_mem_iff_pair
#print axioms nativeActualCompletedJacobian_mem_iff_section
#print axioms nativeActualCompleted_offSection_iff_not_relativeJacobian
end HigherReconstruction.D5ActualAffine
end
