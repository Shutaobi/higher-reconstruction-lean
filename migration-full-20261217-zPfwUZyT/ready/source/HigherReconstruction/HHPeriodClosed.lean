import HigherReconstruction.HHPeriodStableLocus

/-!
# Nonfreeness at the closed point and the residue object

A free cover splits up to a scalar outside the maximal ideal exactly
when it splits. For a residue-field object, its identity is obtained from
the actual identity on R/m by an R-linear map on endomorphisms. This
gives the upper support bound. Nonvanishing is a separate input.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
namespace Support
open scoped Pointwise
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
local notation "m" => IsLocalRing.maximalIdeal R

namespace Cover
variable (c : Cover R M)

omit [IsNoetherianRing R] in
theorem away_maximal : m ∉ locus R c.stable ↔ Module.Free R M := by
  rw [c.away_iff m inferInstance]
  constructor
  · rintro ⟨r,hr,i,hi⟩
    have u : IsUnit r := by
      by_contra h
      exact hr ((IsLocalRing.mem_maximalIdeal r).mpr h)
    obtain ⟨w,hw⟩ := u.exists_left_inv
    have e : c.π.comp (w • i) = LinearMap.id := by
      rw [LinearMap.comp_smul,hi,smul_smul,hw,one_smul]
    letI := Module.Projective.of_split _ _ e
    exact local_free
  · intro h
    obtain ⟨s,e⟩ := Module.projective_lifting_property c.π LinearMap.id c.onto
    exact ⟨1, fun t => (IsLocalRing.mem_maximalIdeal 1).mp t isUnit_one,s,by rwa [one_smul]⟩

theorem closed_nonfree (non : ¬Module.Free R M) : m ∈ nonfree R M := by
  rw [← stable_locus (cover R M)]
  by_contra z
  exact non (((cover R M).away_maximal).mp z)

def identity : c.stable := c.freePart.mkQ LinearMap.id

omit [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M] in
theorem identity_iff (r : R) :
    r • c.identity = 0 ↔ r ∈ (⊤ : Submodule R c.stable).annihilator := by
  rw [c.kills_iff,identity,← map_smul]
  exact Submodule.Quotient.mk_eq_zero _

theorem residue_support (act : Module.End R (R ⧸ m) →ₗ[R] c.stable)
    (unit : act LinearMap.id = c.identity) (nz : c.identity ≠ 0) :
    nonfree R M = {m} := by
  rw [← stable_locus c]
  have h : m ≤ (⊤ : Submodule R c.stable).annihilator := by
    intro r hr
    apply (c.identity_iff r).mp
    have z : r • (LinearMap.id : Module.End R (R ⧸ m)) = 0 := by
      apply LinearMap.ext
      intro x
      change r • x = 0
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk m r * x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr,zero_mul]
    rw [← unit,← map_smul,z,map_zero]
  have p : (⊤ : Submodule R c.stable).annihilator ≠ ⊤ := by
    intro eq
    have z := (c.identity_iff 1).mpr (eq.symm ▸ (Submodule.mem_top : (1:R) ∈ (⊤ : Ideal R)))
    rw [one_smul] at z
    exact nz z
  apply Set.Subset.antisymm
  · rintro t ⟨prime,le⟩
    exact le_antisymm (IsLocalRing.le_maximalIdeal prime.ne_top) (h.trans le)
  · rintro t ht
    rw [show t = m from ht]
    exact ⟨inferInstance,IsLocalRing.le_maximalIdeal p⟩

variable (k : Type u) [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]

theorem finite_iff_nonfree [q : FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] :
    FiniteDimensional k c.stable ↔ nonfree R M ⊆ {m} := by
  letI := c.finite
  rw [← stable_locus c]
  apply finite_iff_closed (k:=k) (R:=R) (M:=c.stable)

end Cover
end Support

end HigherReconstruction.Periodic
