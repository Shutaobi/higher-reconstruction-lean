import HigherReconstruction.HR67OriginalRawChosenFirstLengthRingRead
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare
import HigherReconstruction.HR67OriginalEndFirstArrowLayer

/-! The literal quotient of the original End by its radical square
is the length-at-most-one convolution ring of the same chosen Raw F.
The equivalence reads the already checked first cut on every
original End representative, without making a new coordinate choice. -/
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
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)

def originalRawChosenFirstLengthQuotientRead : Q →ₐ[k] OriginalNativeFirstJetRing k Γq :=
  Ideal.Quotient.liftₐ ((radical Λ)^2)
    (originalRawChosenFirstLengthRingRead E W normal rev timeRows F)
    (fun x hx =>
      (originalRawChosenFirstLengthCut_zero_iff_radicalSquare_actual E W normal rev timeRows F D x).mpr hx)

local notation "qread" => (originalRawChosenFirstLengthQuotientRead D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthQuotientRead_mk (x : Λ) :
    qread (q₂ x) = cut₁ x := rfl

theorem originalRawChosenFirstLengthQuotientRead_bijective :
    Function.Bijective qread := by
  constructor
  · intro u v h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((radical Λ)^2) u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((radical Λ)^2) v
    let f : Λ →ₐ[k] OriginalNativeFirstJetRing k Γq :=
      originalRawChosenFirstLengthRingRead E W normal rev timeRows F
    let j : Λ →ₐ[k] Q := q₂
    have he : f x = f y := h
    have hz : cut₁ (x - y) = 0 := (map_sub f x y).trans (sub_eq_zero.mpr he)
    have hx : x - y ∈ (radical Λ)^2 :=
      (originalRawChosenFirstLengthCut_zero_iff_radicalSquare_actual E W normal rev timeRows F D (x-y)).mp hz
    have hj : j (x - y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact sub_eq_zero.mp ((map_sub j x y).symm.trans hj)
  · intro t
    obtain ⟨x, hx⟩ := originalRawChosenFirstLengthCut_surjective E W normal rev timeRows F t
    exact ⟨q₂ x, (originalRawChosenFirstLengthQuotientRead_mk D E W normal rev timeRows F x).trans hx⟩

def originalRawChosenFirstLengthQuotientEquiv : Q ≃ₐ[k] OriginalNativeFirstJetRing k Γq :=
  AlgEquiv.ofBijective qread
    (originalRawChosenFirstLengthQuotientRead_bijective D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthQuotientEquiv_mk (x : Λ) :
    originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F (q₂ x) = cut₁ x := rfl

#print axioms originalRawChosenFirstLengthQuotientRead_mk
#print axioms originalRawChosenFirstLengthQuotientRead_bijective
#print axioms originalRawChosenFirstLengthQuotientEquiv_mk
end HigherReconstruction.FiniteQuotient.Recognition
