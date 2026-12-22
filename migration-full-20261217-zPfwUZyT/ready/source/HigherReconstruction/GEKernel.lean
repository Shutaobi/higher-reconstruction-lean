import HigherReconstruction.GEFactor
import HigherReconstruction.FZSpecial
import HigherReconstruction.FWFinite

/-!
# No generator agreement is needed for even reduction when its kernel is known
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

variable {P T : Type u} [Ring P] [Algebra K P] [Ring T] [Algebra K T]
    {D : Diagram (0 : Weyl.Vec K) P}

theorem disk_reduction_from_kernel (p : Presented D) (j : P →ₐ[K] T) (hj : Function.Injective j)
    (r : Disk.Quot c →ₐ[K] T) (into : ∀ a, ∃ b, j b = r a)
    (ker : ∀ a, r a = 0 ↔ ∃ y : Disk.Quot c, a = (Disk.t : Base K) • y) :
    ∃ f : Disk.Quot c →ₐ[K] P, Function.Surjective f ∧
      (∀ x, f x = 0 ↔ ∃ y : Disk.Quot c, x = (Disk.t : Base K) • y) ∧
      (∀ i, f (Disk.vertex (Weyl.diskArc c) i) = D.E i) ∧
      (∀ a, f (Disk.standard (Weyl.diskArc c) a) = D.X a) ∧
      ∃ α : P ≃ₐ[K] P, ∀ a, r a = j (α (f a)) := by
  letI := Length.finite p
  obtain ⟨f,fs,fk,fe,fa⟩ := disk_special c p
  exact ⟨f,fs,fk,fe,fa,Fibre.factor f fs j hj r into (fun x => (fk x).trans (ker x).symm)⟩

#print axioms disk_reduction_from_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

