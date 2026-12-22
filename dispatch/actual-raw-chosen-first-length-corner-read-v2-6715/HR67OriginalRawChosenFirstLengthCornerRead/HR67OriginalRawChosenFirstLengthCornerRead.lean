import HigherReconstruction.HR67OriginalRawChosenFirstLengthQuotientEquiv
import HigherReconstruction.HR67OriginalRawChosenFirstLengthFreeVertex

/-! The chosen first-length quotient equivalence preserves the
literal free idempotent and therefore both multiplications by
its complement. No stable kernel result is needed. -/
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
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))
local notation "pB" => (@Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁)
  (originalNativeFirstVertexJet k Γq none))

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "Φ₁" => (originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthQuotientEquiv_freeVertex :
    Φ₁ (q₂ (Standard.C R M).e) = (originalNativeFirstVertexJet k Γq none : B₁) :=
  (originalRawChosenFirstLengthQuotientEquiv_mk D E W normal rev timeRows F (Standard.C R M).e).trans
    (originalRawChosenFirstLengthCut_freeVertex E W normal rev timeRows F)

theorem originalRawChosenFirstLengthQuotientEquiv_survivingCorner (z : Q) :
    Φ₁ (((1 : Q) - q₂ (Standard.C R M).e) * z * ((1 : Q) - q₂ (Standard.C R M).e)) =
      pB * Φ₁ z * pB := by
  let P : Q ≃ₐ[k] B₁ := Φ₁
  let p : Q := 1 - q₂ (Standard.C R M).e
  let r : B₁ := pB
  let e : Q := q₂ (Standard.C R M).e
  let d : B₁ := originalNativeFirstVertexJet k Γq none
  have he : P e = d := originalRawChosenFirstLengthQuotientEquiv_freeVertex D E W normal rev timeRows F
  have hp : P p = r := (map_sub P (1 : Q) e).trans
    (congrArg₂ (fun u v : B₁ => u - v) (map_one P) he)
  change P (p * z * p) = r * P z * r
  calc
    _ = P (p * z) * P p := map_mul P (p * z) p
    _ = (P p * P z) * P p := congrArg (fun y : B₁ => y * P p) (map_mul P p z)
    _ = _ := congrArg₂ (fun u v : B₁ => u * v) (congrArg (fun y : B₁ => y * P z) hp) hp

#print axioms originalRawChosenFirstLengthQuotientEquiv_freeVertex
#print axioms originalRawChosenFirstLengthQuotientEquiv_survivingCorner
end HigherReconstruction.FiniteQuotient.Recognition
