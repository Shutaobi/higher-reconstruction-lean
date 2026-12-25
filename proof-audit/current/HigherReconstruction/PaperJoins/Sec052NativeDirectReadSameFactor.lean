import HigherReconstruction.PaperJoins.Sec052GenericFactorNativeOddPoint
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
universe u
variable {k H O G C U : Type u} [Field k]
  [AddCommGroup H] [Module k H] [AddCommGroup O] [Module k O]
  [AddCommGroup G] [Module k G] [AddCommGroup C] [Module k C]
  [AddCommGroup U] [Module k U]

/-- Exactly the canonical direct pullback is the original marked odd
coefficient after dualizing the actual Γ read.  This is an identity of
all values, not a chosen alternative normalization. -/
theorem nativeDirectReadMatchesFactor52 (e : H ≃ₗ[k] O)
    (old : H ≃ₗ[k] (C →ₗ[k] k)) (rd : G ≃ₗ[k] C)
    (p : C ≃ₗ[k] U) (unwrap : O ≃ₗ[k] (U →ₗ[k] k))
    (mark : ∀ (y : H) (z : C), old y z = unwrap (e y) (p z))
    (x : O) (z : G) :
    (unwrap.trans ((rd.trans p).symm.arrowCongr (LinearEquiv.refl k k))) x z =
      factorNativeOddRead52 e old rd x z := by
  change unwrap x (p (rd z)) = _
  exact (factorNativeOddPointLaw52 e old rd p unwrap mark x z).symm

#print axioms nativeDirectReadMatchesFactor52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
