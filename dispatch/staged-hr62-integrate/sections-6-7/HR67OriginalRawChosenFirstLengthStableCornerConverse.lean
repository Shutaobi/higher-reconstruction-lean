import HigherReconstruction.HR67OriginalRawChosenFirstLengthStableRead
import HigherReconstruction.HR67OriginalRawChosenFirstLengthFreeVertex

/-! The converse corner implication for the very same stable
jet map. The literal free vertex maps to zero by its original
End representative, hence the complement has image one. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical

private theorem ringHom_survivingCorner_read_of_free_zero {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (e z : A) (he : f e = 0) :
    f ((1 - e) * z * (1 - e)) = f z := by
  have hp : f (1 - e) = 1 := by rw [map_sub f, map_one f, he, sub_zero]
  rw [map_mul f, map_mul f, hp, one_mul, mul_one]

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
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "pB" => (@Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁)
  (originalNativeFirstVertexJet k Γq none))

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)
local notation "σ₁" => (originalRawChosenFirstLengthStableRead D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthStableRead_freeVertex_zero :
    σ₁ (originalNativeFirstVertexJet k Γq none) = 0 := by
  let e : Λ := (Standard.C R M).e
  let r : A₀ →ₐ[k] (A₀ ⧸ I₀) := Ideal.Quotient.mkₐ k I₀
  have he : cut₁ e = originalNativeFirstVertexJet k Γq none :=
    originalRawChosenFirstLengthCut_freeVertex E W normal rev timeRows F
  have hq : q₀ e = 0 := ((Standard.C R M).laws k).kills
  calc
    _ = σ₁ (cut₁ e) := congrArg σ₁ he.symm
    _ = r (q₀ e) := originalRawChosenFirstLengthStableRead_cut D E W normal rev timeRows F e
    _ = 0 := (congrArg r hq).trans (map_zero r)

theorem originalRawChosenFirstLengthStableRead_survivingCorner_read (z : B₁) :
    σ₁ (pB * z * pB) = σ₁ z := by
  let f : B₁ →+* (A₀ ⧸ I₀) := AlgHom.toRingHom σ₁
  let e : B₁ := originalNativeFirstVertexJet k Γq none
  have he : f e = 0 := originalRawChosenFirstLengthStableRead_freeVertex_zero D E W normal rev timeRows F
  exact ringHom_survivingCorner_read_of_free_zero f e z he

theorem originalRawChosenFirstLengthStableRead_zero_of_survivingCorner (z : B₁)
    (hz : pB * z * pB = 0) : σ₁ z = 0 :=
  (originalRawChosenFirstLengthStableRead_survivingCorner_read D E W normal rev timeRows F z).symm.trans
    ((congrArg σ₁ hz).trans (map_zero σ₁))

#print axioms originalRawChosenFirstLengthStableRead_freeVertex_zero
#print axioms originalRawChosenFirstLengthStableRead_survivingCorner_read
#print axioms originalRawChosenFirstLengthStableRead_zero_of_survivingCorner
end HigherReconstruction.FiniteQuotient.Recognition
