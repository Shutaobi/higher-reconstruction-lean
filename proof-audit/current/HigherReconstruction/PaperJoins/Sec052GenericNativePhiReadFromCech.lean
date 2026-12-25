import HigherReconstruction.PaperJoins.Sec052GenericSameLiteralCechPhiRead
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
universe u
variable {X Y A B C D : Type u}
/-- Transport a previously verified literal Čech map through the two actual
native resolution reads. Equality of the principal reads is inherited,
not obtained by another choice of Γ isomorphism. -/
theorem nativePhiReadFromCechRead52 (a : X ≃ A) (b : Y ≃ B)
    (e : A ≃ B) (p : A ≃ C) (q : B ≃ D) (loc : C ≃ D)
    (h : ∀ z, q (e z) = loc (p z)) (z : X) :
    (b.trans q) (((a.trans e).trans b.symm) z) = loc ((a.trans p) z) := by
  change q (b (b.symm (e (a z)))) = loc (p (a z))
  rw [b.apply_symm_apply]
  exact h (a z)
#print axioms nativePhiReadFromCechRead52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
