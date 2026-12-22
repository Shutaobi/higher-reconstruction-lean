import HigherReconstruction.FOTravel

/-!
# Vertex transitions in the doubled D₅ graph
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish
open Edge
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)


variable {D} {x : S} {n : ℕ}
theorem at0 (h : x * D.E 0 = x)
    (h0 : Halt D n (x*D.X u₁)) :
    Halt D (n+1) x := by
  apply by_source h
  intro e he
  cases e <;> first | exact h0 | simp [src] at he

theorem at1 (h : x * D.E 1 = x)
    (h0 : Halt D n (x*D.X v₁)) (h1 : Halt D n (x*D.X u₂)) :
    Halt D (n+1) x := by
  apply by_source h
  intro e he
  cases e <;> first | exact h0 | exact h1 | simp [src] at he

theorem at2 (h : x * D.E 2 = x)
    (h0 : Halt D n (x*D.X v₂)) (h1 : Halt D n (x*D.X Edge.plus)) (h2 : Halt D n (x*D.X Edge.minus)) :
    Halt D (n+1) x := by
  apply by_source h
  intro e he
  cases e <;> first | exact h0 | exact h1 | exact h2 | simp [src] at he

theorem at3 (h : x * D.E 3 = x)
    (h0 : Halt D n (x*D.X qplus)) :
    Halt D (n+1) x := by
  apply by_source h
  intro e he
  cases e <;> first | exact h0 | simp [src] at he

theorem at4 (h : x * D.E 4 = x)
    (h0 : Halt D n (x*D.X qminus)) :
    Halt D (n+1) x := by
  apply by_source h
  intro e he
  cases e <;> first | exact h0 | simp [src] at he

#print axioms at2
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish

