import HigherReconstruction.D5GeoDiagram

/-!
# Controlling products of arrows by their actual endpoints
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish
open Edge
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)



def Halt : ℕ → S → Prop
  | 0, x => x = 0
  | n+1, x => ∀ a, Halt n (x*D.X a)

variable {D} {n : ℕ} {x y : S}

theorem halted (D : Diagram b S) (n : ℕ) : Halt D n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Halt];intro a;rw [zero_mul];exact ih

theorem add (h : Halt D n x) (g : Halt D n y) : Halt D n (x+y) := by
  induction n generalizing x y with
  | zero => rw [Halt] at h g ⊢;rw [h,g,zero_add]
  | succ n ih =>
    rw [Halt] at h g ⊢
    intro a
    rw [add_mul]
    exact ih (h a) (g a)

theorem mul (c : S) (h : Halt D n x) : Halt D n (c*x) := by
  induction n generalizing x with
  | zero => rw [Halt] at h ⊢;rw [h,mul_zero]
  | succ n ih =>
    rw [Halt] at h ⊢
    intro a
    rw [mul_assoc]
    exact ih (h a)

theorem follow (h : Halt D (n+1) x) (a : Edge) : Halt D n (x * D.X a) := by
  rw [Halt] at h
  exact h a

theorem wait (h : Halt D n x) : Halt D (n+1) x := by
  induction n generalizing x with
  | zero => rw [Halt] at h;rw [h];exact halted _ _
  | succ n ih => rw [Halt];exact fun a => ih (follow h a)

theorem at_end (D : Diagram b S) (a : Edge) (x : S) :
    x*D.X a*D.E (src (rev a)) = x*D.X a := by rw [mul_assoc,D.target]

theorem by_source {i : V} (h : x * D.E i = x)
    (a : ∀ e : Edge, src e = i → Halt D n (x*D.X e)) : Halt D (n+1) x := by
  rw [Halt]
  intro e
  by_cases hs : src e = i
  · exact a e hs
  · have z : x*D.X e = 0 := by
      calc
        _ = (x*D.E i)*(D.E (src e)*D.X e) := by rw [h,D.source]
        _ = 0 := by rw [←mul_assoc,mul_assoc x,D.ortho,if_neg (Ne.symm hs),mul_zero,zero_mul]
    rw [z]
    exact halted _ _

#print axioms by_source
#print axioms wait
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish

