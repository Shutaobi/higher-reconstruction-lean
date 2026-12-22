import HigherReconstruction.HR67OriginalStableFirstJetAugment
import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableRead
import HigherReconstruction.HR67OriginalRawChosenFirstLengthSurvivingAugment

/-! The actual stable first-jet augmentation in the chosen native
coordinates is the same surviving empty slot. This equality uses
the original cut representatives and the already commuting stable
read, without needing an arrow basis or a native convolution lift. -/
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
local notation "B₁" => (OriginalNativeFirstJetRing k Γq)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "σ₁" => (originalRawChosenFirstLengthStableRead D E W normal rev timeRows F)
local notation "res₁" => (originalNativeFirstSurvivingRestrict Γq k)
local notation "aug₁" => (originalNativeFirstSurvivingAugment Γq k)

theorem originalRawChosenFirstLengthStableRead_augment (z : B₁) :
    originalStableFirstJetAugment D (σ₁ z) = aug₁ (res₁ z) := by
  let f : B₁ →ₐ[k] (A₀ ⧸ I₀) := σ₁
  let u : (A₀ ⧸ I₀) →ₐ[k] k := originalStableFirstJetAugment D
  let s : B₁ → k := fun z₀ => aug₁ (res₁ z₀)
  obtain ⟨x,hx⟩ := originalRawChosenFirstLengthCut_surjective E W normal rev timeRows F z
  have hread : f (cut₁ x) = Ideal.Quotient.mkₐ k I₀ (q₀ x) :=
    originalRawChosenFirstLengthStableRead_cut D E W normal rev timeRows F x
  change u (f z) = s z
  calc
    _ = u (f (cut₁ x)) := congrArg (fun z₀ : B₁ => u (f z₀)) hx.symm
    _ = u (Ideal.Quotient.mkₐ k I₀ (q₀ x)) := congrArg u hread
    _ = originalStableSurvivingScalar D (q₀ x) := originalStableFirstJetAugment_mk D (q₀ x)
    _ = s (cut₁ x) := (originalRawChosenFirstLengthSurvivingAugment_read D E W normal rev timeRows F x).symm
    _ = _ := congrArg s hx

#print axioms originalRawChosenFirstLengthStableRead_augment
end HigherReconstruction.FiniteQuotient.Recognition
