import HigherReconstruction.DiagonalNonlinearPotential

/-!
# Lemma 2.2 for the Eisenbud endomorphism algebra

Input: a finite variable set, a field of characteristic zero and
F ∈ m². The splitting can be supplied or obtained by the theorem;
both resolutions, all comparison arrows and the bare k-linear
multiplicative comparison are constructed. The quotient and
nilpotence amount concern HH⁰ of this same model.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalForms



def Lemma22 (F : P k I) [DecidableEq I] : Prop :=
  ∃ (b : I → P k I) (hb : Splits F b) (_ : ∀ i, constantCoeff (b i) = 0)
    (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (a : KoszulResult hb R U),
    IsLocalRing (HHZero hb a) ∧ positiveHH hb a ^ (Fintype.card I + 2) = ⊥ ∧
      Nonempty ((HHZero hb a ⧸ positiveHH hb a) ≃+* DiagonalZero.T F)

def lemma22_of_split [DecidableEq I] (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2) :
    KoszulResult hb (completedResolution hb (nonlinear_origin h))
      (restrictedResolution hb (nonlinear_origin h)) :=
  absoluteKoszulConstructed hb (nonlinear_origin h)

theorem lemma22 (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2) : Lemma22 F := by
  obtain ⟨b,hb⟩ := has_splitting h
  have he := nonlinear_origin h
  let a := absoluteKoszulConstructed hb he
  refine ⟨b,hb,minimal_split hb he,completedResolution hb he,restrictedResolution hb he,
    a,localHH hb a he,?_,⟨HHQuotient hb a⟩⟩
  rw [show Fintype.card I + 2 = Fintype.card (Option I) + 1 by rw [Fintype.card_option]]
  exact positiveHH_nil hb a

#print axioms lemma22_of_split
#print axioms lemma22
#check lemma22
end
end HigherReconstruction.DiagonalOrdinary
