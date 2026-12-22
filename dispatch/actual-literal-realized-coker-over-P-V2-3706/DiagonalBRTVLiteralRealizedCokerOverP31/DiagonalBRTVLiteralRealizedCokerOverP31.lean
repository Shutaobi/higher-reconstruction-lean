import HigherReconstruction.DiagonalBRTVMatrixReal

/-! The realized probe reads back the literal odd-to-even cokernel
over the same ambient ring, with no descent or stable equivalence yet. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {A : Type u} [CommRing A] {F : A}
set_option maxRecDepth 4700

def literalRealizedCokerOverP31 (Q : Factor A F) :
    Fold.cok Q.realize ≃ₗ[A] Q.cok := by
  let m := (realMatch Q).some
  refine Submodule.Quotient.equiv _ _ m.even ?_
  erw [← LinearMap.range_comp]
  have hm : m.even.toLinearMap.comp (Fold.d₁ Q.realize) = Q.d₁.comp m.odd.toLinearMap :=
    LinearMap.ext m.left
  exact (congrArg LinearMap.range hm).trans
    (LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))

#print axioms literalRealizedCokerOverP31
end HigherReconstruction.PointRecovery.Morita.Z2
end
