import HigherReconstruction.PeifferGeometricCriterion

/-! # The isolated case has zero reduced coefficient and zero cyclic orbit
We use that *the entire source algebra* is finite dimensional. The
vanishing is not requested as extra data about a particular class.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
universe u
variable {k A R B S : Type u} [Field k] [Ring A] [Algebra k A]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]

attribute [local instance] Series.isLocal Series.isNoetherian
namespace Parameter
variable (F : Parameter k A R) [Module.Finite k A]

include F in
theorem reduced_zero : Subsingleton R := by
  have e (x : R) : x = 0 := by
    obtain ⟨a,rfl⟩ := F.onto x
    exact F.largest ⊤ (fun _ _ _ => Submodule.mem_top) (Submodule.mem_top (x:=a))
  exact ⟨fun x y => (e x).trans (e y).symm⟩

private theorem zero_module (C X : Type u) [Ring C] [Subsingleton C] [AddCommGroup X]
    [Module C X] : Subsingleton X := by
  have e (x : X) : x = 0 := by
    rw [← one_smul C x,Subsingleton.elim (1:C) 0,zero_smul]
  exact ⟨fun x y => (e x).trans (e y).symm⟩

include F in
theorem omega_zero : Subsingleton (Omega k R) := by
  letI := F.reduced_zero
  exact zero_module R _

theorem hh_zero : Subsingleton F.actions.HH3 := by
  letI := F.reduced_zero
  exact zero_module (Subring.center R) _

theorem cyclic_zero (x : F.actions.HH3) :
    FixedPhi.cyclic (Subring.center R) x = {0} := by
  letI := F.hh_zero
  ext y
  constructor
  · exact fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  · exact fun _ => ⟨0,Subsingleton.elim _ _⟩

variable [Ring B] [Algebra k B] [Ring S] [Algebra (O k) S] [Algebra k S]
  [IsScalarTower k (O k) S] (G : Parameter k B S) (φ : A ≃ₐ[k] B)

theorem orbit_zero (x : F.actions.HH3) (y : G.actions.HH3) :
    (F.intrinsic G φ).change.transportEquiv '' FixedPhi.cyclic (Subring.center R) x =
      FixedPhi.cyclic (Subring.center S) y := by
  letI : Module.Finite k B := Module.Finite.of_surjective φ.toLinearMap φ.surjective
  letI := G.hh_zero
  rw [F.cyclic_zero,G.cyclic_zero,Set.image_singleton,Subsingleton.elim
    ((F.intrinsic G φ).change.transportEquiv 0) (0:G.actions.HH3)]

#print axioms omega_zero
#print axioms orbit_zero
end Parameter
end HigherReconstruction.ResidueDual

