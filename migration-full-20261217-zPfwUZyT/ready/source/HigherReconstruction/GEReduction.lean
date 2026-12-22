import HigherReconstruction.GEUnique

/-!
# Compatibility of a given even reduction with the marked specialization, from its generators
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

theorem disk_reduction (p : Presented D) (j : P →ₐ[K] T) (r : Disk.Quot c →ₐ[K] T)
    (ht : r (algebraMap (Base K) (Disk.Quot c) (Disk.t : Base K)) = 0)
    (he : ∀ i, r (Disk.vertex (Weyl.diskArc c) i) = j (D.E i))
    (ha : ∀ a, r (Disk.standard (Weyl.diskArc c) a) = j (D.X a)) :
    ∃! f : Disk.Quot c →ₐ[K] P, Function.Surjective f ∧
      (∀ x, f x = 0 ↔ ∃ y : Disk.Quot c, x = (Disk.t : Base K) • y) ∧
      (∀ i, f (Disk.vertex (Weyl.diskArc c) i) = D.E i) ∧
      (∀ a, f (Disk.standard (Weyl.diskArc c) a) = D.X a) ∧
      ∀ x, r x = j (f x) := by
  obtain ⟨f,fs,fk,fe,fa⟩ := disk_special c p
  have ft : f (algebraMap (Base K) (Disk.Quot c) (Disk.t : Base K)) = 0 :=
    (fk _).mpr ⟨1,by rw [Algebra.algebraMap_eq_smul_one]⟩
  have eq : r = j.comp f := by
    apply Fibre.ext r (j.comp f) ht
    · rw [AlgHom.comp_apply,ft,map_zero]
    · intro i;rw [he,AlgHom.comp_apply,fe]
    · intro a;rw [ha,AlgHom.comp_apply,fa]
  refine ⟨f,⟨fs,fk,fe,fa,fun x => DFunLike.congr_fun eq x⟩,?_⟩
  rintro g ⟨_,gk,ge,ga,_⟩
  exact Fibre.ext g f ((gk _).mpr ⟨1,by rw [Algebra.algebraMap_eq_smul_one]⟩) ft
    (fun i => (ge i).trans (fe i).symm) (fun a => (ga a).trans (fa a).symm)

#print axioms disk_reduction
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

