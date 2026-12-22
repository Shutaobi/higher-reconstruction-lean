import HigherReconstruction.JAMax
import HigherReconstruction.JAStable

/-!
# Explicit generation up to one common denominator
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

variable [IsNoetherianRing R] [IsDomain R]

theorem generator (H : Normal R) (P : Ideal R) (hp : P.IsPrime) (low : Low P)
    (nz : P ≠ ⊥) : ∃ z ∈ P, z ≠ 0 ∧ ∃ u ∉ P, ∀ b ∈ P, z ∣ u*b := by
  obtain ⟨a,ha,an⟩ := (Submodule.ne_bot_iff _).mp nz
  obtain ⟨y,hy⟩ := annihilator P hp low ha an
  have divides (b : R) (hb : b ∈ P) : a ∣ b*y := by
    rw [←hy] at hb
    exact hb
  have notDiv : ¬a ∣ y := by
    intro d
    apply hp.one_notMem
    rw [←hy]
    change a ∣ 1*y
    rwa [one_mul]
  have escaping : ∃ z ∈ P, ∃ u ∉ P, z*y = a*u := by
    by_contra bad
    apply notDiv
    apply fractions H P ha an
    intro z hz
    obtain ⟨u,e⟩ := divides z hz
    exact ⟨u,Classical.byContradiction (fun hu => bad ⟨z,hz,u,hu,e⟩),e⟩
  obtain ⟨z,hz,u,hu,e⟩ := escaping
  have zn : z ≠ 0 := by
    intro eq
    have un : u ≠ 0 := fun d => hu (d.symm ▸ P.zero_mem)
    exact mul_ne_zero an un (e.symm.trans (by rw [eq,zero_mul]))
  refine ⟨z,hz,zn,u,hu,fun b hb => ?_⟩
  obtain ⟨t,ht⟩ := divides b hb
  refine ⟨t,mul_left_cancel₀ an ?_⟩
  rw [←mul_assoc,←e,mul_assoc,mul_comm y b,ht,mul_left_comm z a]

#print axioms generator
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

