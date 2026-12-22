import HigherReconstruction.FOBranch

/-!
# The nilpotent loop algebra controls every chain of arrows
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish
open Edge
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)



def Loops : ℕ → S → Prop
  | 0,x => x = 0
  | j+1,x => Loops j (x * P D) ∧ Loops j (x * M D)

theorem zero_loops (j : ℕ) : Loops D j 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Loops,zero_mul,zero_mul];exact ⟨ih,ih⟩

variable {D} (h : Centered D)
include h

theorem loopsP {j : ℕ} {x : S} (h' : Loops D j (x * P D * M D)) :
    Loops D (j+1) (x * P D) := by
  rw [Loops,mul_assoc x (P D) (P D),nilP h,mul_zero]
  exact ⟨zero_loops _ _,h'⟩

theorem loopsM {j : ℕ} {x : S} (h' : Loops D j (x * M D * P D)) :
    Loops D (j+1) (x * M D) := by
  rw [Loops,mul_assoc x (M D) (M D),nilM h,mul_zero]
  exact ⟨h',zero_loops _ _⟩

theorem loops (x : S) : Loops D 4 x := by
  rw [Loops]
  constructor
  · apply loopsP h
    apply loopsM h
    apply loopsP h
    rw [Loops, mul_assoc x, mul_assoc x, mul_assoc x, mate h,mul_zero]
  · apply loopsM h
    apply loopsP h
    apply loopsM h
    rw [Loops, mul_assoc x, mul_assoc x, mul_assoc x, mate' h,mul_zero]

theorem loop_halt {j : ℕ} {x : S} (hx : x * D.E 2 = x) (l : Loops D j x) :
    Halt D (2*j+1) x := by
  induction j generalizing x with
  | zero =>
    rw [Loops] at l
    rw [l];exact halted _ _
  | succ j ih =>
    rw [Loops] at l
    rw [Nat.mul_succ]
    apply fork h hx
    · apply ih _ l.1
      rw [P,←mul_assoc];exact at_end D _ _
    · apply ih _ l.2
      rw [M,←mul_assoc];exact at_end D _ _

theorem at_fork {x : S} (hx : x * D.E 2 = x) :
    Halt D 9 x := loop_halt h hx (loops h x)

#print axioms loops
#print axioms at_fork
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish

