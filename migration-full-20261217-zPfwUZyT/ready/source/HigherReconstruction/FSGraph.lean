import HigherReconstruction.FPComplete
import HigherReconstruction.FRScalar

/-!
# The closed graph comparing two actual adic completions of a common algebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Submodule
universe u
variable {R P : Type u} [CommRing R] [CommRing P]
  {A B E : Type u} [Ring A] [Ring B] [Ring E] [Algebra R A] [Algebra P E]
  {I : Ideal R} {J : Ideal P} {f : B →+* A} {g : B →+* E}


/-- The dense maps need not be injective. -/
def DenseImage (I : Ideal R) (f : B →+* A) : Prop :=
  ∀ (n : ℕ) (x : A), ∃ b : B, f b - x ∈ scalar (I^n) A

def Control (I : Ideal R) (f : B →+* A) (J : Ideal P) (g : B →+* E) (d : ℕ) : Prop :=
  0 < d ∧ ∀ (n : ℕ) (b : B), f b ∈ scalar (I^(d*n)) A → g b ∈ scalar (J^n) E

def Close (I : Ideal R) (f : B →+* A) (J : Ideal P) (g : B →+* E) (x : A) (y : E) : Prop :=
  ∀ n : ℕ, ∃ b : B, f b - x ∈ scalar (I^n) A ∧ g b - y ∈ scalar (J^n) E

namespace Close
variable {x x' : A} {y y' : E}

theorem graph (I : Ideal R) (f : B →+* A) (J : Ideal P) (g : B →+* E) (b : B) :
    Close I f J g (f b) (g b) := fun n => ⟨b,by simp,by simp⟩

theorem flip (h : Close I f J g x y) : Close J g I f y x := by
  intro n
  obtain ⟨b,ha,hb⟩ := h n
  exact ⟨b,hb,ha⟩

theorem add (h : Close I f J g x y) (k : Close I f J g x' y') :
    Close I f J g (x+x') (y+y') := by
  intro n
  obtain ⟨b,ha,hb⟩ := h n
  obtain ⟨c,hc,hd⟩ := k n
  refine ⟨b+c,?_,?_⟩
  · rw [map_add,add_sub_add_comm]; exact (scalar _ _).add_mem ha hc
  · rw [map_add,add_sub_add_comm]; exact (scalar _ _).add_mem hb hd

theorem mul (h : Close I f J g x y) (k : Close I f J g x' y') :
    Close I f J g (x*x') (y*y') := by
  intro n
  obtain ⟨b,ha,hb⟩ := h n
  obtain ⟨c,hc,hd⟩ := k n
  refine ⟨b*c,?_,?_⟩
  · rw [←reduce_equal,map_mul,map_mul,map_mul,(reduce_equal _ _ _).mpr ha,
      (reduce_equal _ _ _).mpr hc]
  · rw [←reduce_equal,map_mul,map_mul,map_mul,(reduce_equal _ _ _).mpr hb,
      (reduce_equal _ _ _).mpr hd]

end Close
#print axioms Close.mul
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

