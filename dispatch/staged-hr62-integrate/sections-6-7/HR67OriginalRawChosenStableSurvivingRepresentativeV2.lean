import HigherReconstruction.HR67OriginalNativeSurvivingZeroArrayLift
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare
import HigherReconstruction.HR67OriginalRawChosenStableFirstSurvivingEquiv

/-! An explicit original End representative for each surviving
coefficient tuple, via the actual F. Its stable first-jet class is
uniquely determined by the coefficients. No equality of whole
stable classes follows from this finite statement. -/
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
local notation "B₁" => (OriginalNativeFirstJetRing k Γq)
local notation "Keep" => OriginalNativeFirstSurvivingPath Γq
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "res₁" => (originalNativeFirstSurvivingRestrict Γq k)

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)

local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "Ξ" => (originalRawChosenStableFirstSurvivingEquiv D E W normal rev timeRows F)

omit [Fintype J] in
def originalRawChosenStableSurvivingRepresentative (y : Keep → k) : Λ :=
  originalRawChosenZeroArrayValue E F (originalNativeFirstSurvivingArrayLift Γq k y)

local notation "rep" => (originalRawChosenStableSurvivingRepresentative E F)

theorem originalRawChosenStableSurvivingRepresentative_read (y : Keep → k) :
    Ξ (Ideal.Quotient.mkₐ k I₀ (q₀ (rep y))) = y := by
  let z : ZeroArray k Γq := originalNativeFirstSurvivingArrayLift Γq k y
  have hc : cut₁ (rep y) = (JetQuotient.cut (pathLength (q:=Γq)) 1 z : B₁) :=
    originalRawChosenFirstLengthCut_value E W normal rev timeRows F z
  calc
    _ = res₁ (cut₁ (rep y)) :=
      originalRawChosenStableFirstSurvivingEquiv_mk D E W normal rev timeRows F (rep y)
    _ = res₁ (JetQuotient.cut (pathLength (q:=Γq)) 1 z) := congrArg res₁ hc
    _ = _ := originalNativeFirstSurvivingArrayLift_read Γq k y

include D in
theorem originalRawChosenStableSurvivingRepresentative_iff (x : Λ) (y : Keep → k) :
    res₁ (cut₁ x) = y ↔
      Ideal.Quotient.mkₐ k I₀ (q₀ x) = Ideal.Quotient.mkₐ k I₀ (q₀ (rep y)) := by
  let j : A₀ →ₐ[k] (A₀ ⧸ I₀) := Ideal.Quotient.mkₐ k I₀
  let e := Ξ
  have hx : e (j (q₀ x)) = res₁ (cut₁ x) :=
    originalRawChosenStableFirstSurvivingEquiv_mk D E W normal rev timeRows F x
  have hy : e (j (q₀ (rep y))) = y :=
    originalRawChosenStableSurvivingRepresentative_read D E W normal rev timeRows F y
  change res₁ (cut₁ x) = y ↔ j (q₀ x) = j (q₀ (rep y))
  exact ⟨fun h => e.injective (hx.trans (h.trans hy.symm)),
    fun h => hx.symm.trans ((congrArg e h).trans hy)⟩

#print axioms originalRawChosenStableSurvivingRepresentative_read
#print axioms originalRawChosenStableSurvivingRepresentative_iff
end HigherReconstruction.FiniteQuotient.Recognition
end
