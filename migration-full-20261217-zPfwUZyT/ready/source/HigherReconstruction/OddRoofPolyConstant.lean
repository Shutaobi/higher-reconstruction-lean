import HigherReconstruction.OddRoofPolyMaster
/-! Constant simplices and propagation of the MC condition. The
time-one MC proof is essential here: the simplexes did not include
it as a separate terminal-point assumption. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] [Fintype I] {z : Labels I} {W : ℕ}
  {G F : Poly k I}

def constant (p : Poly k I) (n : ℕ) : Poly k I := if n = 0 then p else 0

omit [Fintype I] in
theorem stationary {d : ℤ} (hp : G ∈ Pos k I W d) : Time W d (constant G) := by
  apply stream_iff.mp
  constructor
  · intro n
    rw [constant]
    split
    · exact hp
    exact Submodule.zero_mem _
  intro m
  refine ⟨1,fun n hn => ?_⟩
  rw [constant,if_neg (by omega)]
  exact Submodule.zero_mem _

def loop (h : Point z W G) : Step z W G G where
  p := constant G
  q := constant 0
  closed := stationary (mem_space.mpr ⟨h.1,h.2.1⟩)
  field := stationary (Submodule.zero_mem _)
  master := by
    intro n s
    apply Finset.sum_eq_zero
    intro i _
    by_cases h₁ : i.1 = 0
    · by_cases h₂ : i.2 = 0
      · simpa [constant,h₁,h₂] using h.2.2 s
      rw [constant,if_neg h₂,← half_apply,map_zero]
      rfl
    rw [constant,constant,if_neg h₁,← half_apply,map_zero]
    rfl
  gauge := by
    intro n s
    have h₀ : constant G (n+1) s = 0 := by simp [constant]
    rw [h₀,smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro u _
    have hz : constant (0 : Poly k I) u.1 = 0 := by simp [constant]
    rw [hz,← mixed,map_zero]
    rfl
  initial := if_pos rfl
  final := by
    intro c
    refine ⟨0,fun n _ => ?_⟩
    have e : valueAtOne (constant G) n = G := by simp [valueAtOne,constant]
    rw [e,sub_self]
    exact (mem_space.mp ((space k I W 1 c).zero_mem)).2

theorem loop_iff : Nonempty (Step z W G G) ↔ Point z W G :=
  ⟨fun h => h.some.start,fun h => ⟨loop h⟩⟩

theorem Connected.points (r : Connected z W G F) : Point z W G ↔ Point z W F := by
  induction r with
  | rel x y e => exact ⟨fun _ => e.some.finish,fun _ => e.some.start⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h t => exact h.trans t

#print axioms stationary
#print axioms loop
#print axioms loop_iff
#print axioms Connected.points
end HigherReconstruction.OddRoof.DiscChart.Weight
