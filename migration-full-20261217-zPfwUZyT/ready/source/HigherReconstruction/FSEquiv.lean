import HigherReconstruction.FSLimit

/-!
# The unique ring equivalence compatible with the common dense source
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Submodule
universe u
variable {R P : Type u} [CommRing R] [CommRing P]
  {A B E : Type u} [Ring A] [Ring B] [Ring E] [Algebra R A] [Algebra P E]
  {I : Ideal R} {J : Ideal P} {f : B →+* A} {g : B →+* E}


variable [IsAdicComplete I A] [IsAdicComplete J E] {d e : ℕ}
    (da : DenseImage I f) (de : DenseImage J g)
    (ca : Control I f J g d) (ce : Control J g I f e)

include da de ca ce in
theorem same : ∃ Φ : A ≃+* E, (∀ b, Φ (f b) = g b) ∧ (∀ x, Close I f J g x (Φ x)) := by
  choose u hu using Close.exists_limit da ca
  choose v hv using Close.exists_limit de ce
  have comp (b : B) : u (f b) = g b := Close.single ca (hu _) (Close.graph _ _ _ _ b)
  have l (x : A) : v (u x) = x := Close.single ce (hv _) (hu x).flip
  have r (y : E) : u (v y) = y := Close.single ca (hu _) (hv y).flip
  exact ⟨{ toFun := u, invFun := v, left_inv := l, right_inv := r
           map_add' := fun x y => Close.single ca (hu _) ((hu x).add (hu y))
           map_mul' := fun x y => Close.single ca (hu _) ((hu x).mul (hu y)) },
    comp,hu⟩

omit [IsAdicComplete I A] [IsAdicComplete J E] in
theorem continuous_order {x : A} {y : E} (c : Control I f J g d)
    (h : Close I f J g x y) (n : ℕ) (hx : x ∈ scalar (I^(d*n)) A) :
    y ∈ scalar (J^n) E := by
  obtain ⟨b,ha,hb⟩ := h (d*n)
  have l : n ≤ d*n := Nat.le_mul_of_pos_left n c.1
  rw [←reduce_zero,←lower l hb,reduce_zero]
  exact c.2 n b (by simpa only [sub_add_cancel] using (scalar _ _).add_mem ha hx)

#print axioms same
#print axioms continuous_order
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

