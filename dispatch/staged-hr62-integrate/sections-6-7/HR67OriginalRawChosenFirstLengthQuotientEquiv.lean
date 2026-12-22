import HigherReconstruction.HR67OriginalRawChosenFirstLengthRingRead
import HigherReconstruction.HR67OriginalRawChosenFirstLengthAugment
import HigherReconstruction.HR67OriginalEndFirstArrowLayer

/-! The quotient by the actual radical square of the original End is
the native length ≤ 1 convolution ring of this same marked F. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => Ideal.Quotient.mkₐ k ((radical Λ)^2)
local notation "X" => (C R M).data k
variable (F : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)

def originalRawChosenFirstLengthQuotientRead : Q →ₐ[k] OriginalNativeFirstJetRing k Γq :=
  Ideal.Quotient.liftₐ ((radical Λ)^2)
    (originalRawChosenFirstLengthRingRead E W normal rev timeRows F)
    (fun x hx =>
      (originalRawChosenFirstLengthCut_zero_iff_actual_radicalSquare D E F W normal rev timeRows x).mpr hx)

theorem originalRawChosenFirstLengthQuotientRead_mk (x : Λ) :
    originalRawChosenFirstLengthQuotientRead D E W normal rev timeRows F (q₂ x) = cut₁ x := rfl

theorem originalRawChosenFirstLengthQuotientRead_bijective :
    Function.Bijective (originalRawChosenFirstLengthQuotientRead D E W normal rev timeRows F) := by
  constructor
  · intro u v h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((radical Λ)^2) u
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((radical Λ)^2) v
    change cut₁ x = cut₁ y at h
    have hz : cut₁ (x-y) = 0 := by rw [map_sub,h,sub_self]
    have he :=
      (originalRawChosenFirstLengthCut_zero_iff_actual_radicalSquare D E F W normal rev timeRows (x-y)).mp hz
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  · intro t
    obtain ⟨x,hx⟩ := originalRawChosenFirstLengthCut_surjective E W normal rev timeRows F t
    exact ⟨q₂ x,hx⟩

def originalRawChosenFirstLengthQuotientEquiv : Q ≃ₐ[k] OriginalNativeFirstJetRing k Γq :=
  AlgEquiv.ofBijective (originalRawChosenFirstLengthQuotientRead D E W normal rev timeRows F)
    (originalRawChosenFirstLengthQuotientRead_bijective D E W normal rev timeRows F)

theorem originalRawChosenFirstLengthQuotientEquiv_mk (x : Λ) :
    originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F (q₂ x) = cut₁ x := rfl

#print axioms originalRawChosenFirstLengthQuotientRead_mk
#print axioms originalRawChosenFirstLengthQuotientRead_bijective
#print axioms originalRawChosenFirstLengthQuotientEquiv_mk
end HigherReconstruction.FiniteQuotient.Recognition
end
