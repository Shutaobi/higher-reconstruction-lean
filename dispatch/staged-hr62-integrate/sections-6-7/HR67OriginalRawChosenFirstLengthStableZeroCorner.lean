import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableKernelRepresentative
import HigherReconstruction.HR67OriginalRawChosenFirstLengthCornerRead
import HigherReconstruction.HR67OriginalEndStableCornerJetKernel

/-! For the same chosen F, a zero stable image forces the native
surviving corner to vanish. Use its original End representative
in the actual quotient kernel, and transport the two original
corner factors along the checked first-length equivalence. -/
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

local notation "pB" => (@Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁)
  (originalNativeFirstVertexJet k Γq none))

theorem originalRawChosenFirstLengthStableRead_zero_survivingCorner (z : B₁) (hz : σ₁ z = 0) :
    pB * z * pB = 0 := by
  let P : Q ≃ₐ[k] B₁ := Φ₁
  let p : Q := 1 - q₂ (Standard.C R M).e
  let r : B₁ := pB
  obtain ⟨w, hw, hq⟩ :=
    (originalRawChosenFirstLengthStableRead_zero_iff_readKernelRepresentative D E W normal rev timeRows F z).mp hz
  have hm : P (q₂ w) = z :=
    (originalRawChosenFirstLengthQuotientEquiv_mk D E W normal rev timeRows F w).trans hw
  have hzero : p * q₂ w * p = 0 := originalEndRadicalSquare_survivingCorner_zero D w hq
  have hc : P (p * q₂ w * p) = r * P (q₂ w) * r :=
    originalRawChosenFirstLengthQuotientEquiv_survivingCorner D E W normal rev timeRows F (q₂ w)
  change r * z * r = 0
  calc
    _ = r * P (q₂ w) * r := congrArg (fun z₀ : B₁ => r * z₀ * r) hm.symm
    _ = P (p * q₂ w * p) := hc.symm
    _ = 0 := (congrArg P hzero).trans (map_zero P)

#print axioms originalRawChosenFirstLengthStableRead_zero_survivingCorner
end HigherReconstruction.FiniteQuotient.Recognition
