import D5GeoKMUniversalOriginalVFrameUniversalPointCover
import D5GeoKMOriginalResidualAmbientTransition
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The five named original pivots cover every prime of every actual
v-side affine frame cut. The exact five principal denominators are
products of the marked U or V coordinates of that frame. Their
unit-ideal condition is preserved by any ring map, including the
literal native base-change map. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u v

/-- The residue fraction field detects precisely membership in the
original prime ideal; a prime need not be closed or K-rational. -/
private def actualPrimePoint {A : Type*} [CommRing A] (p : PrimeSpectrum A) :
    A →+* FractionRing (A ⧸ p.asIdeal) :=
  (algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp (Ideal.Quotient.mk p.asIdeal)

private theorem actualPrimePoint_ne_zero {A : Type*} [CommRing A] (p : PrimeSpectrum A) (a : A) :
    actualPrimePoint p a ≠ 0 ↔ a ∉ p.asIdeal := by
  constructor
  · intro h ha
    apply h
    change algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))
      (Ideal.Quotient.mk p.asIdeal a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro h hzero
    apply h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))
    change actualPrimePoint p a = algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)) 0
    rw [map_zero]
    exact hzero

variable (K : Type u) [Field K] [CharZero K]

def actualOriginalVFramePivotDenominator (frame : Fin 4 → Bool) (r : Fin 5) :
    ActualOriginalVFrameCut K frame :=
  ∏ j, Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
    (if j.castSucc < r then actualOriginalVFrameU K frame j else actualOriginalVFrameV K frame j)

def actualOriginalVChangingSlots (frame : Fin 4 → Bool) (r : Fin 5) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => frame j ≠ actualOriginalVFrameOfPivot r j)

/-- The actual target chart denominator is literally the ambient
product of the X_j whose chosen coordinates change. -/
omit [CharZero K] in
theorem actualOriginalVFramePivotDenominator_switch (frame : Fin 4 → Bool) (r : Fin 5) :
    actualOriginalVFramePivotDenominator K frame r =
      Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
        (switchDenominator K (actualOriginalVChangingSlots frame r)) := by
  classical
  rw [actualOriginalVFramePivotDenominator, switchDenominator, map_prod, actualOriginalVChangingSlots,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.castSucc < r
  · by_cases hf : frame j = true
    · simp [actualOriginalVFrameU, actualOriginalVFrameOfPivot, hj, hf]
    · simp [actualOriginalVFrameU, actualOriginalVFrameOfPivot, hj, hf]
  · by_cases hf : frame j = true
    · simp [actualOriginalVFrameV, actualOriginalVFrameOfPivot, hj, hf]
    · have hf' : frame j = false := Bool.eq_false_iff.mpr hf
      simp [actualOriginalVFrameV, actualOriginalVFrameOfPivot, hj, hf']

theorem actualOriginalVFrame_pivot_prime_cover (frame : Fin 4 → Bool)
    (p : PrimeSpectrum (ActualOriginalVFrameCut K frame)) :
    ∃ r : Fin 5, p ∈ PrimeSpectrum.basicOpen (actualOriginalVFramePivotDenominator K frame r) := by
  let t := actualPrimePoint p
  obtain ⟨r, hr⟩ := actualOriginalVFrame_universal_pivot_cover K frame t
  refine ⟨r, (PrimeSpectrum.mem_basicOpen _ _).mpr ?_⟩
  apply (actualPrimePoint_ne_zero p _).mp
  change t (actualOriginalVFramePivotDenominator K frame r) ≠ 0
  rw [actualOriginalVFramePivotDenominator, map_prod, Finset.prod_ne_zero_iff]
  intro j _
  by_cases h : j.castSucc < r
  · rw [if_pos h]
    exact hr.1 j (show j.val < r.val from h)
  · rw [if_neg h]
    exact hr.2 j (Nat.le_of_not_gt (show ¬ j.val < r.val from h))

theorem actualOriginalVFrame_pivot_prime_cover_pullback
    {A : Type v} [CommRing A] (frame : Fin 4 → Bool) (f : ActualOriginalVFrameCut K frame →+* A)
    (p : PrimeSpectrum A) :
    ∃ r : Fin 5, p ∈ PrimeSpectrum.basicOpen (f (actualOriginalVFramePivotDenominator K frame r)) := by
  obtain ⟨r, hr⟩ := actualOriginalVFrame_pivot_prime_cover K frame (PrimeSpectrum.comap f p)
  refine ⟨r, (PrimeSpectrum.mem_basicOpen _ _).mpr ?_⟩
  have h := (PrimeSpectrum.mem_basicOpen _ _).mp hr
  simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using h

theorem actualOriginalVFrame_pivot_open_cover_pullback
    {A : Type v} [CommRing A] (frame : Fin 4 → Bool) (f : ActualOriginalVFrameCut K frame →+* A) :
    (⨆ r : Fin 5, PrimeSpectrum.basicOpen (f (actualOriginalVFramePivotDenominator K frame r))) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup, TopologicalSpace.Opens.mem_top, iff_true]
  exact actualOriginalVFrame_pivot_prime_cover_pullback K frame f p

theorem actualOriginalVFrame_pivot_denominators_span_pullback
    {A : Type v} [CommRing A] (frame : Fin 4 → Bool) (f : ActualOriginalVFrameCut K frame →+* A) :
    Ideal.span (Set.range (fun r : Fin 5 => f (actualOriginalVFramePivotDenominator K frame r))) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (actualOriginalVFrame_pivot_open_cover_pullback K frame f)

#print axioms actualOriginalVFramePivotDenominator_switch
#print axioms actualOriginalVFrame_pivot_prime_cover
#print axioms actualOriginalVFrame_pivot_prime_cover_pullback
#print axioms actualOriginalVFrame_pivot_open_cover_pullback
#print axioms actualOriginalVFrame_pivot_denominators_span_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
