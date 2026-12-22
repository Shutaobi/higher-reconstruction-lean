import D5ActualCechPullbackSameOpenFixture

/-! The actual inverse images of a given original cover cover the
actual pullback scheme. No chart affineness or adic assertion is
made by this set-theoretic fact. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {X Y : Scheme.{u}} {m : ℕ}

theorem nativeActualInverseAtlas_cover (g : Y ⟶ X) (U : Fin m → X.Opens)
    (cover : (⨆ i, U i) = ⊤) : (⨆ i, nativeActualInverseAtlas g U i) = ⊤ := by
  apply top_unique
  intro y _
  have yIn : g.base y ∈ (⨆ i, U i) := by
    rw [cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp yIn
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

#print axioms nativeActualInverseAtlas_cover
end HigherReconstruction.D5ActualAffine
end
