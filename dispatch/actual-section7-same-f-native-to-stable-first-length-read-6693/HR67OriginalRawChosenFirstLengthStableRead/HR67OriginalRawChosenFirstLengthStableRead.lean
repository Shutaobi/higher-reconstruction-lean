import HigherReconstruction.HR67OriginalRawChosenFirstLengthQuotientEquiv
import HigherReconstruction.HR67OriginalEndStableRadicalSquareImageJetMap

/-! The actual stable-jet map, in the original chosen native
first-length coordinates. The composite through the inverse
same-F comparison agrees on every literal original End
representative. No kernel comparison is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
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
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "B₁" => (OriginalNativeFirstJetRing k Γq)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "Φ₁" => (originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F)
local notation "θ₁" => (originalStableRadicalSquareImageJetMap k R M)

def originalRawChosenFirstLengthStableRead : B₁ →ₐ[k] (A₀ ⧸ I₀) :=
  AlgHom.comp θ₁ (AlgEquiv.toAlgHom (AlgEquiv.symm Φ₁))

local notation "σ₁" => (originalRawChosenFirstLengthStableRead D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthStableRead_apply (z : B₁) :
    σ₁ z = θ₁ ((AlgEquiv.symm Φ₁) z) := rfl

theorem originalRawChosenFirstLengthStableRead_mk (x : Λ) :
    σ₁ (Φ₁ (q₂ x)) = Ideal.Quotient.mkₐ k I₀ (q₀ x) := by
  let P : Q ≃ₐ[k] B₁ := Φ₁
  let T : Q →ₐ[k] (A₀ ⧸ I₀) := θ₁
  change T (P.symm (P (q₂ x))) = _
  exact (congrArg T (P.symm_apply_apply (q₂ x))).trans
    (originalStableRadicalSquareImageJetMap_mk k R M x)

theorem originalRawChosenFirstLengthStableRead_cut (x : Λ) :
    σ₁ (cut₁ x) = Ideal.Quotient.mkₐ k I₀ (q₀ x) :=
  (congrArg σ₁ (originalRawChosenFirstLengthQuotientEquiv_mk D E W normal rev timeRows F x).symm).trans
    (originalRawChosenFirstLengthStableRead_mk D E W normal rev timeRows F x)

theorem originalRawChosenFirstLengthStableRead_comp :
    AlgHom.comp σ₁ (originalRawChosenFirstLengthRingRead E W normal rev timeRows F) =
      AlgHom.comp (Ideal.Quotient.mkₐ k I₀) q₀ := by
  apply AlgHom.ext
  intro x
  exact originalRawChosenFirstLengthStableRead_cut D E W normal rev timeRows F x

theorem originalRawChosenFirstLengthStableRead_surjective : Function.Surjective σ₁ := by
  let P : Q ≃ₐ[k] B₁ := Φ₁
  exact (originalStableRadicalSquareImageJetMap_surjective k R M).comp P.symm.surjective

#print axioms originalRawChosenFirstLengthStableRead_apply
#print axioms originalRawChosenFirstLengthStableRead_mk
#print axioms originalRawChosenFirstLengthStableRead_cut
#print axioms originalRawChosenFirstLengthStableRead_comp
#print axioms originalRawChosenFirstLengthStableRead_surjective
end HigherReconstruction.FiniteQuotient.Recognition
