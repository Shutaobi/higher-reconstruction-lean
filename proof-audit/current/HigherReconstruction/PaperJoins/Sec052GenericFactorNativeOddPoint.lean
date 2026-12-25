import HigherReconstruction.PaperJoins.Sec052NativeGammaCechGeneric
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
universe u
variable {k H O G C U : Type u} [Field k]
  [AddCommGroup H] [Module k H] [AddCommGroup O] [Module k O]
  [AddCommGroup G] [Module k G] [AddCommGroup C] [Module k C]
  [AddCommGroup U] [Module k U]

/-- Coefficient from the original odd comparison, followed by the literal
full dual of the native Γ-to-Čech read (not an arbitrary selected dual map). -/
def factorNativeOddRead52 (e : H ≃ₗ[k] O) (old : H ≃ₗ[k] (C →ₗ[k] k))
    (rd : G ≃ₗ[k] C) : O ≃ₗ[k] (G →ₗ[k] k) :=
  e.symm.trans (old.trans (rd.symm.arrowCongr (LinearEquiv.refl k k)))

theorem factorNativeOddPointLaw52 (e : H ≃ₗ[k] O) (old : H ≃ₗ[k] (C →ₗ[k] k))
    (rd : G ≃ₗ[k] C) (p : C ≃ₗ[k] U) (unwrap : O ≃ₗ[k] (U →ₗ[k] k))
    (mark : ∀ (y : H) (z : C), old y z = unwrap (e y) (p z))
    (x : O) (z : G) :
    factorNativeOddRead52 e old rd x z = unwrap x (p (rd z)) := by
  change old (e.symm x) (rd z) = _
  exact (mark (e.symm x) (rd z)).trans
    (congrArg (fun v : O => unwrap v (p (rd z))) (e.apply_symm_apply x))

#print axioms factorNativeOddRead52
#print axioms factorNativeOddPointLaw52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
