import D5ActualOriginalVVRelativeSwitchedJet
import Mathlib.Tactic.Ring

/-! Exact first component of the actual original switched jet,
and the inverse first-jet formula used when a true overlap
coordinate has already been shown to be a multiplicative inverse. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K] (r : Fin 5) (J : Finset (Fin 4))

omit [CharZero K] in
theorem originalVVRelativeSwitchedJet_fst (dp dq : EAt K r) (a : SwitchedPivot K r J) :
    (originalVVRelativeSwitchedJet K r J dp dq a).fst = a := by
  let f : SwitchedPivot K r J →+* SwitchedPivot K r J :=
    (TrivSqZeroExt.fstHom (SwitchedPivot K r J) (SwitchedPivot K r J)
      (SwitchedPivot K r J)).toRingHom.comp (originalVVRelativeSwitchedJet K r J dp dq)
  have h : f = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pivotSwitchDenominator K r J))
    apply RingHom.ext
    intro a₀
    change (originalVVRelativeSwitchedJet K r J dp dq (openSwitchedPivot K r J a₀)).fst =
      openSwitchedPivot K r J a₀
    rw [originalVVRelativeSwitchedJet_read, actualSqZeroScalarMap_fst, originalVVRelativePivotJet_fst]
  exact RingHom.congr_fun h a

theorem actualVV_inverse_jet_snd {R : Type u} [CommRing R] {a b : TrivSqZeroExt R R}
    (h : a * b = 1) :
    b.snd = -(b.fst ^ 2) * a.snd := by
  have h0 : a.fst * b.fst = 1 := congrArg TrivSqZeroExt.fst h
  have h1 : a.fst * b.snd + b.fst * a.snd = 0 :=
    (actualJet_snd_mul (x := a) (y := b)).symm.trans (congrArg TrivSqZeroExt.snd h)
  have e : a.fst * b.snd = -(b.fst * a.snd) := eq_neg_of_add_eq_zero_left h1
  calc
    _ = b.fst * (a.fst * b.snd) := by
      rw [← mul_assoc, mul_comm b.fst a.fst, h0, one_mul]
    _ = b.fst * (-(b.fst * a.snd)) := congrArg _ e
    _ = _ := by ring

#print axioms originalVVRelativeSwitchedJet_fst
#print axioms actualVV_inverse_jet_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
