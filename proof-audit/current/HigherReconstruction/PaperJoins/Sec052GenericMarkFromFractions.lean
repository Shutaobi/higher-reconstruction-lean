import HigherReconstruction.PaperJoins.Sec052GenericFactorNativeOddPoint
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
universe u
variable {X C U H O N K : Type u}
/-- Every genuine old class has an actual fraction representative.
The two provided fraction formulas suffice to prove equality on ALL
classes before dualizing. No use of a chosen basis or continuity. -/
theorem allReadFromFractions52
    (c : X ≃ C) (p : X → U) (old : H → C → K) (e : H → O)
    (unwrap : O → U → K) (layer : N → X) (slot : N → U)
    (surj : Function.Surjective layer)
    (ho : ∀ y n, old y (c (layer n)) = unwrap (e y) (slot n))
    (hp : ∀ n, p (layer n) = slot n) :
    ∀ (y : H) (z : C), old y z = unwrap (e y) (p (c.symm z)) := by
  intro y z
  obtain ⟨n,hn⟩ := surj (c.symm z)
  have hz : c (layer n) = z := (congrArg c hn).trans (c.apply_symm_apply z)
  calc
    _ = old y (c (layer n)) := congrArg (old y) hz.symm
    _ = unwrap (e y) (slot n) := ho y n
    _ = unwrap (e y) (p (layer n)) := congrArg (unwrap (e y)) (hp n).symm
    _ = _ := congrArg (fun v => unwrap (e y) (p v)) hn

#print axioms allReadFromFractions52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
