import HigherReconstruction.PeifferPSComplete
import HigherReconstruction.PeifferNodeLocalBase
import HigherReconstruction.PeifferNodeFlat

/-! # The actual maximal-ideal completeness hypothesis for the formal node -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]

open IsLocalRing SeriesRing.Completion
attribute [local instance] fixed_local coneAlgebra cone_noetherian
set_option maxHeartbeats 1200000

theorem coord_origin (x : Fixed k) : coord (0,0,0) x.val = residue k x := by
  change coeff 0 (coeff 0 (coeff 0 x.val)) = _
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply]
  rfl

variable [NeZero (2:k)]

theorem below_one (x : Fixed k) : Below 1 x.val 0 ↔ residue k x = 0 := by
  constructor
  · intro h
    rw [←coord_origin,h (0,0,0) (by change 0+(0+0)/2 < (1:ℕ);decide),map_zero]
  · intro h p hp
    rw [map_zero]
    by_contra nz
    obtain ⟨n,hn⟩ := even_coeff x p nz
    unfold level at hp
    have e : p=(0,0,0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
    rw [e,coord_origin,h] at nz
    exact nz rfl

theorem first_component (x : Complete k) :
    x ∈ extended (origin k) ↔ residue k (completed k x)=0 := by
  obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective (origin k) (cone k) x
  have e := (ker_eq (origin k) 1).trans (pow_one _)
  rw [←e]
  change AdicCompletion.evalₐ (origin k) 1 (AdicCompletion.mk (origin k) (cone k) f) = 0 ↔
    residue k (glue k (AdicCompletion.mk (origin k) (cone k) f))=0
  rw [AdicCompletion.evalₐ_mk,Ideal.Quotient.eq_zero_iff_mem,glue_mk,←below_one]
  have h := at_limit f 1
  rw [power_iff]
  exact ⟨fun g => h.symm.trans g,fun g => h.trans g⟩

theorem maximal_map :
    (extended (origin k)).map (completed k).toRingEquiv = maximalIdeal (Fixed k) := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective _ (completed k).toRingEquiv.surjective,maximal]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (first_component x).mp hx
  · intro h
    obtain ⟨x,rfl⟩ := (completed k).surjective y
    exact ⟨x,(first_component x).mpr h,rfl⟩

theorem node_complete (k : Type u) [Field k] [NeZero (2:k)] :
    IsAdicComplete (maximalIdeal (Fixed k)) (Fixed k) := by
  rw [←maximal_map]
  exact transport _ (completed k).toRingEquiv (complete (origin k))

#print axioms maximal_map
#print axioms node_complete
end HigherReconstruction.ResidueDual.Node.Cech

