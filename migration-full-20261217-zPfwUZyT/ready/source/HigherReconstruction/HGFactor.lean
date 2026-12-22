import HigherReconstruction.HEHom

/-!
# The unique identified quotient from two epimorphisms with the same kernel
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



variable {K P Q W : Type u} [Field K] [Ring P] [Ring Q] [Ring W] [Algebra K P]
    [Algebra K Q] [Algebra K W]

theorem common (f : W →ₐ[K] P) (g : W →ₐ[K] Q)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ker : ∀ a, f a=0 ↔ g a=0) :
    ∃ e : P ≃ₐ[K] Q, ∀ a, e (f a)=g a := by
  have eq (a b : W) : f a=f b ↔ g a=g b := by
    rw [← sub_eq_zero,←map_sub,ker,map_sub,sub_eq_zero]
  have copy := hf
  choose h hh using copy
  let u (x : P) := g (h x)
  have hu (x : W) : u (f x)=g x := (eq _ _).mp (hh _)
  let e : P →ₐ[K] Q := {
    toFun := u
    map_zero' := by rw [←map_zero f,hu,map_zero]
    map_one' := by rw [←map_one f,hu,map_one]
    map_add' := by
      intro x y
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,rfl⟩ := hf y
      rw [←map_add,hu,hu,hu,map_add]
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,rfl⟩ := hf y
      rw [←map_mul,hu,hu,hu,map_mul]
    commutes' := fun r => by rw [← f.commutes,hu,g.commutes] }
  have bij : Function.Bijective e := by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,rfl⟩ := hf y
      change u (f a)=u (f b) → _
      rw [hu,hu]
      exact (eq a b).mpr
    · intro y
      obtain ⟨a,rfl⟩ := hg y
      exact ⟨f a,hu _⟩
  exact ⟨AlgEquiv.ofBijective e bij,hu⟩

#print axioms common

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

