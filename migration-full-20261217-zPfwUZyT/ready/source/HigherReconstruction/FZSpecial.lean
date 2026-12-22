import HigherReconstruction.FZFibre

/-!
# Comparison with any ordinary preprojective presentation, preserving all marks
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2100000

variable {P : Type u} [Ring P] [Algebra K P]
    {D : Diagram (0 : Weyl.Vec K) P}

theorem disk_special (c : K) (p : Presented D) :
    ∃ f : Disk.Quot c →ₐ[K] P, Function.Surjective f ∧
      (∀ x, f x = 0 ↔ ∃ y : Disk.Quot c, x = (Disk.t : Base K) • y) ∧
      (∀ i, f (Disk.vertex (Weyl.diskArc c) i) = D.E i) ∧
      (∀ a, f (Disk.standard (Weyl.diskArc c) a) = D.X a) := by
  let e := (Fibre.presented c).change D p
  refine ⟨e.toAlgHom.comp (Fibre.proj c),e.surjective.comp (Fibre.onto c),?_,?_,?_⟩
  · intro x
    rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,map_eq_zero_iff _ e.injective,Fibre.ker]
  · exact (Fibre.presented c).lift_e D p.one
  · exact (Fibre.presented c).lift_a D p.one

#print axioms disk_special
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

