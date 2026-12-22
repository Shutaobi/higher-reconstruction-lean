import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import HigherReconstruction.FRPresent

/-!
# An exact kernel and an even-valued image determine the other presentation up to automorphism
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]


variable {P T : Type u} [Ring P] [Algebra K P] [Module.Finite K P] [Ring T] [Algebra K T]

theorem factor (f : B →ₐ[K] P) (fs : Function.Surjective f)
    (j : P →ₐ[K] T) (hj : Function.Injective j)
    (r : B →ₐ[K] T) (into : ∀ a, ∃ b, j b = r a)
    (ker : ∀ a, f a = 0 ↔ r a = 0) :
    ∃ α : P ≃ₐ[K] P, ∀ a, r a = j (α (f a)) := by
  have eq (x y : B) : f x = f y ↔ r x = r y := by
    rw [←sub_eq_zero,←map_sub,ker,map_sub,sub_eq_zero]
  have fs' := fs
  choose g hg using fs'
  choose k hk using into
  let u (x : P) := k (g x)
  have v (x : B) : j (u (f x)) = r x := (hk _).trans ((eq _ _).mp (hg _))
  let e : P →ₐ[K] P :=
    { toFun := u
      map_zero' := by apply hj;rw [map_zero j,←map_zero f,v,map_zero]
      map_one' := by apply hj;rw [map_one j,←map_one f,v,map_one]
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := fs x
        obtain ⟨b,rfl⟩ := fs y
        apply hj
        rw [←map_add f,v,map_add r,map_add j,v,v]
      map_mul' := by
        intro x y
        obtain ⟨a,rfl⟩ := fs x
        obtain ⟨b,rfl⟩ := fs y
        apply hj
        rw [←map_mul f,v,map_mul r,map_mul j,v,v]
      commutes' := by
        intro k
        apply hj
        rw [j.commutes,←f.commutes,v,r.commutes] }
  have ei : Function.Injective e := by
    intro x y h
    obtain ⟨a,rfl⟩ := fs x
    obtain ⟨b,rfl⟩ := fs y
    exact (eq a b).mpr ((v a).symm.trans ((congrArg j h).trans (v b)))
  have es : Function.Surjective e := LinearMap.surjective_of_injective (f:=e.toLinearMap) ei
  exact ⟨AlgEquiv.ofBijective e ⟨ei,es⟩,fun x => (v x).symm⟩

#print axioms factor
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre

