import HigherReconstruction.JAPrincipal
import HigherReconstruction.FLMap
import HigherReconstruction.FGForward

/-!
# The actual local regularity criterion at height at most one
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open FiniteQuotient.Recognition.Periodic.Depth
variable [IsNoetherianRing R] [IsDomain R]

theorem regular (H : Normal R) (P : Ideal R) [hp : P.IsPrime] (low : Low P) :
    regularSystem P := by
  letI := localPrime P (loc P)
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (loc P) P.primeCompl_le_nonZeroDivisors
  by_cases h : P = ⊥
  · refine ⟨[],?_,by trivial⟩
    exact (show P.map (Prime.into P) = ⊥ from
      (congrArg (Ideal.map (Prime.into P)) h).trans (by rw [Ideal.map_bot])).symm.trans (Prime.extended P)
  obtain ⟨z,hz,ne,u,hu,g⟩ := generator H P hp low h
  have nz : Prime.into P z ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective (loc P) P.primeCompl_le_nonZeroDivisors)).mpr ne
  refine ⟨[Prime.into P z],?_,?_,?_⟩
  · rw [ideal,ideal,bot_sup_eq,←Prime.extended P]
    apply le_antisymm
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_map_of_mem _ hz)
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change Prime.into P b ∈ Ideal.span {Prime.into P z}
    obtain ⟨t,ht⟩ := g b hb
    obtain ⟨s,hs⟩ := (IsLocalization.map_units (loc P) (⟨u,hu⟩ : P.primeCompl)).exists_left_inv
    change s * Prime.into P u = 1 at hs
    apply Ideal.mem_span_singleton.mpr
    refine ⟨s * Prime.into P t,?_⟩
    rw [mul_left_comm (Prime.into P z),←map_mul,←ht,map_mul,←mul_assoc,hs,one_mul]
  · trivial
  · intro w hw
    exact (Depth.nil w).mpr ((mul_eq_zero.mp ((Depth.nil _).mp hw)).resolve_left nz)

#print axioms regular
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

