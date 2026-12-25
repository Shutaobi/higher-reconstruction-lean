import HigherReconstruction.PaperJoins.Sec052GenericMarkFromFractions
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
universe u
variable {X Y N : Type u}
/-- A common literal fraction read identifies maps on every class,
before any dual/cohomology transport. -/
theorem sameReadFromFractions52 (layer : N → X) (p q : X → Y)
    (slot : N → Y) (surj : Function.Surjective layer)
    (hp : ∀ n, p (layer n) = slot n)
    (hq : ∀ n, q (layer n) = slot n) :
    ∀ x, p x = q x := by
  intro x
  obtain ⟨n,rfl⟩ := surj x
  exact (hp n).trans (hq n).symm
#print axioms sameReadFromFractions52
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
