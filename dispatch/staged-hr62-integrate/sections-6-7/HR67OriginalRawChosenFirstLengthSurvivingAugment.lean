import HigherReconstruction.HR67OriginalNativeFirstSurvivingEmptyRead
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare
import HigherReconstruction.HR67OriginalRawChosenZeroArrayAugment
import HigherReconstruction.HR67OriginalStableSurvivingScalar

/-! Restricting the first cut of the original chosen F to the
surviving short paths reads its surviving empty path as the
original End augmentation coordinate, hence as the actual
stable character of the same Corner.read. -/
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
local notation "L" => (pathLength (q:=Γq))
local notation "Jet₁" => (JetQuotient.Jet L k 1)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "res₁" => (originalNativeFirstSurvivingRestrict Γq k)
local notation "aug₁" => (originalNativeFirstSurvivingAugment Γq k)

theorem originalRawChosenFirstLengthSurvivingAugment_pi (x : Λ) :
    aug₁ (res₁ (cut₁ x)) = D.π x (some ()) := by
  obtain ⟨y, rfl⟩ := originalRawChosenZeroArrayValue_surjective E F x
  have hc := originalRawChosenFirstLengthCut_value E W normal rev timeRows F y
  have ha := congrFun (originalRawChosenZeroArrayValue_augment_fromPCEmpty D E F y) (some ())
  calc
    _ = aug₁ (res₁ (JetQuotient.cut L 1 y)) :=
      congrArg (fun z : Jet₁ => aug₁ (res₁ z)) hc
    _ = originalNativeZeroAugment y (some ()) := originalNativeFirstSurvivingAugment_cut Γq k y
    _ = _ := ha.symm

theorem originalRawChosenFirstLengthSurvivingAugment_read (x : Λ) :
    aug₁ (res₁ (cut₁ x)) = originalStableSurvivingScalar D (q₀ x) :=
  (originalRawChosenFirstLengthSurvivingAugment_pi D E W normal rev timeRows F x).trans
    (originalStableSurvivingScalar_read D x).symm

#print axioms originalRawChosenFirstLengthSurvivingAugment_pi
#print axioms originalRawChosenFirstLengthSurvivingAugment_read
end HigherReconstruction.FiniteQuotient.Recognition
