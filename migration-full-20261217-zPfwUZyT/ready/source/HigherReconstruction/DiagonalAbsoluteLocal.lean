import HigherReconstruction.DiagonalAbsoluteZero

/-! # The degree-zero assertion of §2.2, including the indicated quotient -/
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
open DiagonalZero DiagonalForms
variable {R : Resolution (regularL hb)} {U : Resolution ((dgAlpha hb).res R.J)}
variable [DecidableEq I] (a : KoszulResult hb R U)

def toTjurina : HHZero hb a →+* T F :=
  (quotient F).comp (identifyRing hb a).toRingHom

theorem toTjurina_surjective : Function.Surjective (toTjurina hb a) :=
  (quotient_onto F).comp (identifyRing hb a).surjective

abbrev positiveHH : Ideal (HHZero hb a) := RingHom.ker (toTjurina hb a)

theorem positiveHH_eq :
    positiveHH hb a = (positive F).map (identifyRing hb a).symm.toRingHom := by
  ext x
  rw [Ideal.mem_map_iff_of_surjective (identifyRing hb a).symm.toRingHom (identifyRing hb a).symm.surjective]
  constructor
  · intro h
    exact ⟨identifyRing hb a x,h,(identifyRing hb a).symm_apply_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change quotient F (identifyRing hb a ((identifyRing hb a).symm y)) = 0
    rw [RingEquiv.apply_symm_apply]
    exact hy

theorem positiveHH_nil :
    positiveHH hb a ^ (Fintype.card (Option I) + 1) = ⊥ := by
  rw [positiveHH_eq,← Ideal.map_pow,positive_pow F _ (Nat.lt_succ_self _),Ideal.map_bot]

def HHQuotient : (HHZero hb a ⧸ positiveHH hb a) ≃+* T F :=
  RingHom.quotientKerEquivOfSurjective (toTjurina_surjective hb a)

theorem HHQuotient_apply (x : HHZero hb a) :
    HHQuotient hb a (Ideal.Quotient.mk (positiveHH hb a) x) = toTjurina hb a x := rfl

theorem localHH (h : Nonlinear (embedPotential F)) : IsLocalRing (HHZero hb a) := by
  letI : IsLocalRing (A F) := local_koszul F h
  letI : Nontrivial (HHZero hb a) := (identifyRing hb a).toEquiv.nontrivial
  exact IsLocalRing.of_surjective' (identifyRing hb a).symm.toRingHom
    (identifyRing hb a).symm.surjective

theorem lemma22_zero (h : Nonlinear (embedPotential F)) :
    IsLocalRing (HHZero hb a) ∧ IsNilpotent (positiveHH hb a) ∧
      Nonempty ((HHZero hb a ⧸ positiveHH hb a) ≃+* T F) :=
  ⟨localHH hb a h,⟨_,positiveHH_nil hb a⟩,⟨HHQuotient hb a⟩⟩

#print axioms positiveHH_nil
#print axioms localHH
#print axioms lemma22_zero
end
end HigherReconstruction.DiagonalOrdinary
