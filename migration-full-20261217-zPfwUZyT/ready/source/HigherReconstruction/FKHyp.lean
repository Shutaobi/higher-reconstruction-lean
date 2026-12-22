import HigherReconstruction.FKNoeth
import HigherReconstruction.FKVariable

/-!
# Formal hypersurfaces: principal kernel, local structure, residue field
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



include π surj

theorem quotient_noetherian [Fintype J] : IsNoetherianRing R := by
  letI := finite_noetherian k J
  exact isNoetherianRing_of_surjective _ _ π.toRingHom surj

theorem onto_residue [IsLocalRing R] :
    Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)) := by
  intro y
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨G,rfl⟩ := surj r
  refine ⟨constantCoeff G,?_⟩
  change Ideal.Quotient.mk _ (algebraMap k R (constantCoeff G)) = _
  rw [←π.commutes,Ideal.Quotient.eq,←map_sub]
  change algebraMap k (MvPowerSeries J k) (constantCoeff G) - G ∈
    Ideal.comap π (maximalIdeal R)
  rw [eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ surj)]
  change ¬IsUnit (C (constantCoeff G) - G)
  rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
  exact not_isUnit_zero

include nz ker in
def presentation :
    letI := π.toRingHom.toAlgebra
    Hyp (MvPowerSeries J k) R := by
  letI := π.toRingHom.toAlgebra
  refine ⟨F,fun y z h => mul_left_cancel₀ nz h,surj,fun x => ?_⟩
  change x ∈ RingHom.ker π ↔ _
  rw [ker,Ideal.mem_span_singleton]
  exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩,fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩

#print axioms quotient_noetherian
#print axioms onto_residue
#print axioms presentation
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

