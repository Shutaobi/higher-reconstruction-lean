import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableKernelCoefficients
import HigherReconstruction.HR67OriginalNativeFirstSurvivingRingRestriction
import HigherReconstruction.HR67AlgHomSameZeroFiberEquiv

/-! The actual post-deletion first jet is the convolution ring
on the original surviving short paths for this same F. Read the
comparison on the original stable quotient and on every literal
path index. Neither a new potential nor a new presentation
is chosen. -/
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
local notation "S₁" => (OriginalNativeFirstSurvivingRing Γq k)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "res₁" => (originalNativeFirstSurvivingRingRestrict Γq k)
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "σ₁" => (originalRawChosenFirstLengthStableRead D E W normal rev timeRows F)

theorem originalRawChosenStableFirstSurviving_sameZeroFiber (z : B₁) :
    σ₁ z = 0 ↔ res₁ z = 0 :=
  (originalRawChosenFirstLengthStableRead_zero_iff_survivingCoefficients
    D E W normal rev timeRows F z).trans
      (originalNativeFirstSurvivingRingRestrict_zero_iff Γq k z).symm

def originalRawChosenStableFirstSurvivingEquiv : (A₀ ⧸ I₀) ≃ₐ[k] S₁ :=
  algHom_surjectiveSameZeroFiberEquiv σ₁ res₁
    (originalRawChosenStableFirstSurviving_sameZeroFiber D E W normal rev timeRows F)
    (originalRawChosenFirstLengthStableRead_surjective D E W normal rev timeRows F)
    (originalNativeFirstSurvivingRingRestrict_surjective Γq k)

local notation "Ξ" => (originalRawChosenStableFirstSurvivingEquiv D E W normal rev timeRows F)

theorem originalRawChosenStableFirstSurvivingEquiv_apply (z : B₁) :
    Ξ (σ₁ z) = res₁ z :=
  algHom_surjectiveSameZeroFiberEquiv_apply σ₁ res₁
    (originalRawChosenStableFirstSurviving_sameZeroFiber D E W normal rev timeRows F)
    (originalRawChosenFirstLengthStableRead_surjective D E W normal rev timeRows F)
    (originalNativeFirstSurvivingRingRestrict_surjective Γq k) z

theorem originalRawChosenStableFirstSurvivingEquiv_mk (x : Λ) :
    Ξ (Ideal.Quotient.mkₐ k I₀ (q₀ x)) = res₁ (cut₁ x) :=
  (congrArg Ξ (originalRawChosenFirstLengthStableRead_cut D E W normal rev timeRows F x).symm).trans
    (originalRawChosenStableFirstSurvivingEquiv_apply D E W normal rev timeRows F (cut₁ x))

theorem originalRawChosenStableFirstSurvivingEquiv_mk_coeff
    (x : Λ) (p : OriginalNativeFirstSurvivingPath Γq) :
    Ξ (Ideal.Quotient.mkₐ k I₀ (q₀ x)) p = cut₁ x p.val :=
  (congrFun (originalRawChosenStableFirstSurvivingEquiv_mk D E W normal rev timeRows F x) p).trans
    (originalNativeFirstSurvivingRingRestrict_apply Γq k (cut₁ x) p)

#print axioms originalRawChosenStableFirstSurviving_sameZeroFiber
#print axioms originalRawChosenStableFirstSurvivingEquiv_apply
#print axioms originalRawChosenStableFirstSurvivingEquiv_mk
#print axioms originalRawChosenStableFirstSurvivingEquiv_mk_coeff
end HigherReconstruction.FiniteQuotient.Recognition
