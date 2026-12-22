import HigherReconstruction.FKHyp

/-!
# Ordinary algebra and singular locus for an actual formal equation
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open IsLocalRing MvPowerSeries Depth Standard
open scoped Classical
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] {J : Type}
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
  (π : MvPowerSeries J k →ₐ[k] R) (surj : Function.Surjective π)
  {F : MvPowerSeries J k} (nz : F ≠ 0) (ker : RingHom.ker π = Ideal.span {F})



variable [Fintype J] [IsLocalRing R] [IsDomain R] {d : ℕ}
    (dim : Fintype.card J = d + 1) (mcm : AtLeast R (R × M) d)

include π surj nz ker dim mcm

omit [Module k M] [IsScalarTower k R M] in
theorem equation_free : FreeOnRegular R M := by
  letI := π.toRingHom.toAlgebra
  letI := quotient_noetherian π surj
  letI := finite_noetherian k J
  letI : IsDomain (MvPowerSeries J k) := NoZeroDivisors.to_isDomain _
  have hp := ambient k J
  rw [dim] at hp
  exact free_generator (presentation π surj nz ker) hp mcm

variable (gd : ThreeBound R (Module.End R (R × M))ᵐᵒᵖ)
include gd

theorem equation_support (P : Ideal R) [P.IsPrime] :
    ResidueDual.Series.supportIdeal R ((Standard.C R M).A k) ≤ P ↔ ¬regularSystem P := by
  letI := quotient_noetherian π surj
  exact (support_singular gd (equation_free π surj nz ker dim mcm) k P).trans
    (not_congr (regular_iff_system P))

theorem equation_finite :
    Module.Finite k ((Standard.C R M).A k) ↔
      ∀ (P : Ideal R) [P.IsPrime], P ≠ maximalIdeal R → regularSystem P := by
  letI := quotient_noetherian π surj
  rw [finite_iff_isolated gd (equation_free π surj nz ker dim mcm) k (onto_residue π surj)]
  exact ⟨fun u P hp ne => (regular_iff_system P).mp (u P ne),
    fun u P hp ne => (regular_iff_system P).mpr (u P ne)⟩

#print axioms equation_free
#print axioms equation_support
#print axioms equation_finite
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

