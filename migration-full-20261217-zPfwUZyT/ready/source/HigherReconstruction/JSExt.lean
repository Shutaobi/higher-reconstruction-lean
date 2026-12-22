import HigherReconstruction.JSFinite

/-!
The unrestricted free presentation used for the actions computes a finite Ext².
The finite-rank lifts are never used to *choose* those actions.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Odd.ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R X Y Z P Q : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (l : Slice R Y P X) (r : Slice R Z Q Y)
    [Module.Projective R P] [Module.Projective R Q] [Module.Finite R X]
set_option maxHeartbeats 450000

theorem finite_twice :
    ∃ z : Module.End R Z, Twice l r LinearMap.id z ∧ Module.Finite R (LinearMap.range z) := by
  have hf : Module.Finite R (LinearMap.range (LinearMap.id : Module.End R X)) := by
    exact Module.Finite.of_injective _ (LinearMap.range (LinearMap.id : Module.End R X)).subtype_injective
  obtain ⟨b,hb,fb⟩ := finite_lift l _ hf
  obtain ⟨z,hz,fz⟩ := finite_lift r b fb
  exact ⟨z,⟨b,hb,hz⟩,fz⟩

include l in
theorem finite_cokernel : Module.Finite R (Cokernel r) := by
  obtain ⟨z,hz,fz⟩ := finite_twice l r
  let p : (LinearMap.range z →ₗ[R] R) →ₗ[R] Cokernel r :=
    (cl r).comp (LinearMap.lcomp R R z.rangeRestrict)
  apply Module.Finite.of_surjective p
  intro x
  obtain ⟨w,rfl⟩ := cl_onto r x
  exact ⟨w.comp (LinearMap.range z).subtype,hz.congr Twice.id w⟩

theorem Free.finite_ext (R X : Type u) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup X] [Module R X] [Module.Finite R X] :
    Module.Finite R (Free.Ext R X) :=
  finite_cokernel (Free.step R X) (Free.step R (Free.syz R X))

#print axioms finite_twice
#print axioms finite_cokernel
#print axioms Free.finite_ext
end HigherReconstruction.D5Contact.Formal.Geometry.Odd.ExtTwo
