import D5ActualCompletedOffSectionJacobianSupport
import D5ActualLocalizedMoreDenominators
import HigherReconstruction.GGZariski

/-! The two actual dy,dz cuts suffice for the manuscript's all-prime
Off obligation because they cover its exact completed smooth open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) {M N : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
  [AddCommGroup N] [Module (Local.BaseRing c) N]

theorem nativeActualCompleted_Off_of_two_principal_reads
    (f : M →ₗ[Local.BaseRing c] N)
    (hy : Function.Bijective (RegularPair.localized (P := M) (T := N) (Local.dy c) f))
    (hz : Function.Bijective (RegularPair.localized (P := M) (T := N) (Local.dz c) f)) :
    Zariski.Off (X := M) (Y := N) c f := by
  intro p hp smooth
  have outside : ¬ RingHom.ker (Local.readSection c) ≤ p :=
    (Zariski.smooth_iff c p).mp smooth
  let q : PrimeSpectrum (Local.BaseRing c) := ⟨p, hp⟩
  have hnot : ¬ (Local.dy c ∈ p ∧ Local.dz c ∈ p) :=
    fun both => outside ((nativeActualCompletedSection_mem_iff_pair c q).mpr both)
  classical
  rcases not_and_or.mp hnot with hy' | hz'
  · exact actualLocalized_bijective_of_more_denominators f
      (Submonoid.powers_le.mpr (show Local.dy c ∈ p.primeCompl from hy')) hy
  · exact actualLocalized_bijective_of_more_denominators f
      (Submonoid.powers_le.mpr (show Local.dz c ∈ p.primeCompl from hz')) hz

#print axioms nativeActualCompleted_Off_of_two_principal_reads
end HigherReconstruction.D5ActualAffine
end
