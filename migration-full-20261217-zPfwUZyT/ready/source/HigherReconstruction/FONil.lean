import HigherReconstruction.FOLoops

/-!
# A uniform bound for undeformed D₅ arrow words, without enumerating paths
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish
open Edge
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)



variable {D}

theorem from_vertex {x : S} {i : V} {n : ℕ}
    (hx : x * D.E i = x) (h : Halt D n (D.E i)) : Halt D n x := by
  simpa only [hx] using mul x h

theorem word {x : S} {n : ℕ} (h : Halt D n x) (w : List Edge) (hw : n ≤ w.length) :
    x * (w.map D.X).prod = 0 := by
  induction n generalizing x w with
  | zero => rw [Halt] at h;rw [h,zero_mul]
  | succ n ih =>
    cases w with
    | nil => exact absurd hw (Nat.not_succ_le_zero _)
    | cons a w =>
      rw [List.map_cons,List.prod_cons,←mul_assoc]
      exact ih (follow h a) w (Nat.le_of_succ_le_succ hw)

variable (h : Centered D)
include h

theorem tip : Halt D 11 (D.E 0) := by
  apply at0 (D.idem 0)
  erw [D.source u₁]
  apply at1 (D.target u₁)
  · rw [h.tip];exact halted _ _
  · exact at_fork h (at_end D u₂ _)

theorem chain : Halt D 12 (D.E 1) := by
  apply at1 (D.idem 1)
  · exact from_vertex (at_end D v₁ _) (tip h)
  · exact wait (wait (at_fork h (at_end D u₂ _)))

theorem vertex (i : V) : Halt D 12 (D.E i) := by
  fin_cases i
  · exact wait (tip h)
  · exact chain h
  · exact wait (wait (wait (at_fork h (D.idem 2))))
  · exact wait (wait (at3 (D.idem 3) (at_fork h (at_end D qplus _))))
  · exact wait (wait (at4 (D.idem 4) (at_fork h (at_end D qminus _))))

theorem halt : Halt D 12 1 := by
  rw [Halt]
  intro a
  rw [one_mul,←D.source a]
  exact follow (vertex h (src a)) a

theorem nilpotent (w : List Edge) (hw : 12 ≤ w.length) : (w.map D.X).prod = 0 := by
  simpa only [one_mul] using word (halt h) w hw

#print axioms halt
#print axioms nilpotent
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish

