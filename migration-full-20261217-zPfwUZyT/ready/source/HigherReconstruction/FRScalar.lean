import HigherReconstruction.FPScalar

/-!
# Central reduction is functorial in the target algebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



variable (I : Ideal R) (f : B →ₐ[R] S)

theorem reduce_onto : Function.Surjective (reduce I B) := Ideal.Quotient.mk_surjective

theorem reduce_equal (x y : B) : reduce I B x = reduce I B y ↔ x - y ∈ scalar I B := by
  rw [←sub_eq_zero,←map_sub,reduce_zero]

theorem preserve {x : B} (hx : x ∈ scalar I B) : f x ∈ scalar I S := by
  rw [mem_scalar] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [map_smul];exact scalar_smul hr _
  · intro x y hx hy;rw [map_add];exact (scalar _ _).add_mem hx hy

def onMod : Mod I B →ₐ[R] Mod I S :=
  Ideal.Quotient.liftₐ _ ((reduce I S).comp f)
    (fun _ hx => (reduce_zero _).mpr (preserve _ f hx))

theorem onMod_reduce (x : B) : onMod I f (reduce I B x) = reduce I S (f x) := rfl

#print axioms onMod_reduce
#print axioms reduce_equal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

