import HigherReconstruction.DiagonalBRTVNativeSizedRightAllConeTest31

/-! This is the literal closed-arrow to natural strict map in the actual sized right category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalWeights DiagonalNativeSizedRight31 DiagonalTriangle
universe u
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k}
variable {X Y Z : ModuleR Q} {p q n : ℤ}

theorem sizedRightAll_cones31 (Q : Source.{u,u+1,u+1} k) : (sizedRightAllTable31 Q).Cones := by
  intro X Y f
  refine ⟨coneOf (sizedRightNaturalOfClosed31 f),Cell.test (sizedRightNaturalOfClosed31 f),Subtype.ext (sizedRightNaturalOfClosed_read31 f),?_⟩
  intro T
  exact DiagonalTriangle.bij_quasi _ _ (Cell.bij _ T)

#print axioms sizedRightAll_cones31

end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
