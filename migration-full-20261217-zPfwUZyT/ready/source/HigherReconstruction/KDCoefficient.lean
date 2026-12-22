import HigherReconstruction.PeifferFull

/-!
# The literal length-zero Λ coefficients as all degree-zero cohomology classes.
No active-corner or minimal-model hypothesis is needed.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS
open PeifferLinear PeifferBridge TwoTerm
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 3900
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

def coefficientCycle (a : Λ) : At.cycles (full W).W (full W).d 0 := by
  have h : W.i a ∈ (full W).W 0 := W.i_mem a
  refine ⟨W.i a,h,?_⟩
  have d := (full W).valid.shift h
  rw [full_nonpositive W (0+1) (by decide),Submodule.mem_bot] at d
  exact d

def coefficient (a : Λ) : H (full W) 0 :=
  (At.boundaries (full W).W (full W).d 0).mkQ (coefficientCycle W a)

theorem coefficient_read (a : Λ) : fullH0 W (coefficient W a) = W.words.fragment.q a :=
  (fullH0_mk W (coefficientCycle W a)).trans (aug_coeff W a)

theorem coefficient_onto : Function.Surjective (coefficient W) := by
  intro x
  obtain ⟨a,h⟩ := W.words.fragment.q_surjective (fullH0 W x)
  exact ⟨a,(fullH0 W).injective ((coefficient_read W a).trans h)⟩

#print axioms coefficient_read
#print axioms coefficient_onto
end HigherReconstruction.PeifferBar.Adjoined
