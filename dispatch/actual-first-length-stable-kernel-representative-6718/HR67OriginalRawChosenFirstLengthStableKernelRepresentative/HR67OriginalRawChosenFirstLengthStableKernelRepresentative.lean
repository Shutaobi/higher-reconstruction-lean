import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableRead
import HigherReconstruction.HR67OriginalStableImageJetKernelRepresentative

/-! A native length-one representative with zero stable image has
an original End lift in the actual free-idempotent quotient kernel.
The lift has the same entire first cut, not just the same empty part. -/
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
local notation "σ₁" => (originalRawChosenFirstLengthStableRead D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthStableRead_zero_iff_readKernelRepresentative (z : B₁) :
    σ₁ z = 0 ↔ ∃ w : Λ, cut₁ w = z ∧ q₀ w = 0 := by
  let P : Q ≃ₐ[k] B₁ := Φ₁
  let T : Q →ₐ[k] (A₀ ⧸ I₀) := originalStableRadicalSquareImageJetMap k R M
  let r : A₀ →ₐ[k] (A₀ ⧸ I₀) := Ideal.Quotient.mkₐ k I₀
  constructor
  · intro hz
    have ht : T (P.symm z) = 0 :=
      (originalRawChosenFirstLengthStableRead_apply D E W normal rev timeRows F z).symm.trans hz
    obtain ⟨w, hw, hq⟩ :=
      (originalStableRadicalSquareImageJetMap_zero_iff_readKernelRepresentative k R M (P.symm z)).mp ht
    have hm : P (q₂ w) = cut₁ w :=
      originalRawChosenFirstLengthQuotientEquiv_mk D E W normal rev timeRows F w
    have hn : cut₁ w = z := hm.symm.trans ((congrArg P hw).trans (P.apply_symm_apply z))
    exact ⟨w, hn, hq⟩
  · rintro ⟨w, hw, hq⟩
    calc
      σ₁ z = σ₁ (cut₁ w) := congrArg σ₁ hw.symm
      _ = r (q₀ w) := originalRawChosenFirstLengthStableRead_cut D E W normal rev timeRows F w
      _ = 0 := (congrArg r hq).trans (map_zero r)

#print axioms originalRawChosenFirstLengthStableRead_zero_iff_readKernelRepresentative
end HigherReconstruction.FiniteQuotient.Recognition
