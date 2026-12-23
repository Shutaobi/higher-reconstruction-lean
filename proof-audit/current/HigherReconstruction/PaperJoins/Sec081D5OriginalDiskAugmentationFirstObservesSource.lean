import HigherReconstruction.PaperJoins.Sec081D5OriginalStructuralSheafSelectedRead
import HigherReconstruction.D5GeoCompletedChartCoordinates
import HigherReconstruction.D5GeoCechSurface
import HigherReconstruction.D5GeoCompletedChartLinear

/-! First conjunct of the actual Cech.ObservesFaceSums, with no j to choose
and no observation assumed. The supplied singleton arrows are the original
Ambient-linear chart reads; in the physical instance they are sheaf restriction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open GenericDoubleRoot Singular Cech
universe u
set_option autoImplicit false

variable {K Λ : Type u} [Field K] [Ring Λ]
  [Algebra (Cartan K) (Base K)] [Algebra (Cartan K) Λ] [Algebra (HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K) Λ]
  [IsScalarTower (Cartan K) (HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K) Λ]
  {m : ℕ} {E F : Finset (Fin m) → Type u}
  [∀ s, Ring (E s)] [∀ s, Algebra (Cartan K) (E s)] [∀ s, Algebra (HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K) (E s)]
  [IsScalarTower (Cartan K) (HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K) (Cech.Slots E 0)]
  [∀ s, AddCommGroup (F s)] [∀ s, Module (Cartan K) (F s)]
  {D Z : Type u} [CommRing D] [CommRing Z] [Algebra (Base K) D] [Algebra D Z]
  [Algebra (HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K) Z]
  [Algebra D (Base K ⊗[Cartan K] Λ)] [IsScalarTower (Base K) D (Base K ⊗[Cartan K] Λ)]
  [Algebra D (Base K ⊗[Cartan K] Cech.Slots E 0)]
  [IsScalarTower (Base K) D (Base K ⊗[Cartan K] Cech.Slots E 0)]
  (L : Square (Cartan K) (Base K) (HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K) D Z)
  (hΛ : Original L Λ) (hE : Original L (Cech.Slots E 0))
  (readA : ∀ s : Cech.Intersection m 0, Λ →ₐ[HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Ambient K] E s.val)
  (β : ∀ s, (Base K ⊗[Cartan K] E s) ≃ₗ[Cartan K] F s)

/-- This is the full first test demanded in D5GeoCechStages:29, with
read on the right defined from exactly the same singleton map as on the left. -/
theorem originalDiskAugmentObservesAllSingletons22
    (a : Base K) (v : Λ) (I : Cech.Intersection m 0) :
    Cech.baseSlotsEquiv (Base K) β 0
      (diskAugment L hΛ hE (Cech.augmentationAlg E readA) (a ⊗ₜ[Cartan K] v)) I =
      β I.val (a ⊗ₜ[Cartan K] readA I v) := by
  rw [diskAugment_tmul]
  exact congrFun
    (DFunLike.congr_fun (Cech.baseSlotsEquiv_eq (Base K) β 0)
      (a ⊗ₜ[Cartan K] Cech.augmentationAlg E readA v)) I

#print axioms originalDiskAugmentObservesAllSingletons22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
