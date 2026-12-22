import HigherReconstruction.DiagonalBRTVActualBoundedAcyclicCyclesProjective31

/-! A projective source term lifts into the actual boundary
surjection of a bounded acyclic target. The target terms and
target cycles need not be projective. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalEnriched (Acyclic)
universe u v
variable {R : Type u} [CommRing R] {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]

theorem boundedAcyclic_liftProjectiveCycleMap31 (A : BoundedCoh R) (hA : Acyclic A.cochain)
    (i : ℤ) (f : P →ₗ[R] A.cochain.X (i+1)) (hf : ∀ x, A.cochain.d (i+1) (f x) = 0) :
    ∃ g : P →ₗ[R] A.cochain.X i, ∀ x, A.cochain.d i (g x) = f x := by
  let f' : P →ₗ[R] boundedAcyclicCycles31 A (i+1) := f.codRestrict _ hf
  obtain ⟨g,hg⟩ := Module.projective_lifting_property
    (boundedAcyclicIntoCycles31 A i) f' (boundedAcyclicIntoCycles_surjective31 A hA i)
  exact ⟨g, fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

#print axioms boundedAcyclic_liftProjectiveCycleMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
