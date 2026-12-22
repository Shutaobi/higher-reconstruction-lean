import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableZeroCorner
import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableCornerConverse
import HigherReconstruction.HR67OriginalNativeFirstSurvivingSandwich

/-! The kernel of the actual stable map in the first-length
coordinates of the same F is precisely vanishing on the
original short paths avoiding the free vertex. The two
corner implications and the native coefficient mask are
separate inputs already on these exact carriers. -/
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
local notation "B₁" => (OriginalNativeFirstJetRing k Γq)
local notation "L" => (pathLength (q:=Γq))
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))
local notation "θ₁" => (originalStableRadicalSquareImageJetMap k R M)
local notation "pB" => (@Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁)
  (originalNativeFirstVertexJet k Γq none))

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "σ₁" => (originalRawChosenFirstLengthStableRead D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthStableRead_zero_iff_survivingCoefficients (z : B₁) :
    σ₁ z = 0 ↔
      ∀ p : JetQuotient.Short L 1, ¬ GradedQuiver.Visits Γq none p.val.val → z p = 0 := by
  have hc : σ₁ z = 0 ↔ pB * z * pB = 0 :=
    ⟨originalRawChosenFirstLengthStableRead_zero_survivingCorner D E W normal rev timeRows F z,
     originalRawChosenFirstLengthStableRead_zero_of_survivingCorner D E W normal rev timeRows F z⟩
  exact hc.trans (originalNativeFirstJet_survivingSandwich_zero_iff k Γq z)

theorem originalRawChosenFirstLengthStableImageJetMap_mk_zero_iff_survivingCoefficients (x : Λ) :
    θ₁ (q₂ x) = 0 ↔
      ∀ p : JetQuotient.Short L 1, ¬ GradedQuiver.Visits Γq none p.val.val → cut₁ x p = 0 := by
  have hread : σ₁ (cut₁ x) = θ₁ (q₂ x) :=
    (originalRawChosenFirstLengthStableRead_cut D E W normal rev timeRows F x).trans
      (originalStableRadicalSquareImageJetMap_mk k R M x).symm
  have h := originalRawChosenFirstLengthStableRead_zero_iff_survivingCoefficients
    D E W normal rev timeRows F (cut₁ x)
  exact ⟨fun hz => h.mp (hread.trans hz), fun hc => hread.symm.trans (h.mpr hc)⟩

#print axioms originalRawChosenFirstLengthStableRead_zero_iff_survivingCoefficients
#print axioms originalRawChosenFirstLengthStableImageJetMap_mk_zero_iff_survivingCoefficients
end HigherReconstruction.FiniteQuotient.Recognition
