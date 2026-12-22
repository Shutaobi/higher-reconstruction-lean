import HigherReconstruction.HR67OriginalNativeFirstSurvivingArrowLayerLabels
import HigherReconstruction.HR67OriginalRawChosenFirstLengthSurvivingAugment

/-! On an original End representative with zero surviving scalar,
the same F produces an element of the actual surviving additive
arrow layer. At each surviving original arrow label its read is
the very same coefficient of the original native short cut. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] [Fintype J]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Λ" => Module.End R (R × M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "res₁" => (originalNativeFirstSurvivingRestrict Γq k)
local notation "aug₁" => (originalNativeFirstSurvivingAugment Γq k)

def originalRawChosenFirstLengthSurvivingArrowLayerValue (x : Λ)
    (hx : originalStableSurvivingScalar D (q₀ x) = 0) :
    originalNativeFirstSurvivingArrowLayer Γq k :=
  ⟨res₁ (cut₁ x), LinearMap.mem_ker.mpr
    ((originalRawChosenFirstLengthSurvivingAugment_read D E W normal rev timeRows F x).trans hx)⟩

theorem originalRawChosenFirstLengthSurvivingArrowLayerLabel_read (x : Λ)
    (hx : originalStableSurvivingScalar D (q₀ x) = 0)
    (j : OriginalNativeFirstSurvivingLoopLabel q) :
    originalNativeFirstSurvivingArrowLayerLabelEquiv q k
        (originalRawChosenFirstLengthSurvivingArrowLayerValue D E W normal rev timeRows F x hx) j =
      cut₁ x (originalNativeFirstSurvivingArrowPathOfLabel q j).val.val := rfl

#print axioms originalRawChosenFirstLengthSurvivingArrowLayerLabel_read
end HigherReconstruction.FiniteQuotient.Recognition
