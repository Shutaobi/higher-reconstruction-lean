import D5ActualOriginalOldSameUExtReflectedMiddleFrame
import D5ActualOriginalOldTransportAnchorRefinement
import D5ActualChartFreeRetractSubopen
import D5ActualChartFreeRetractReindex
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! A genuine finite free frame of the same original U near
each old point gives a genuine finite free frame of the reflected
old middle near that point. The inverse anchor is the original one.
The two frame equations hold on every smaller open; no global
splitting, chosen U realization, or derived assertion is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
local notation "Y₀" => independentOldRawScheme K
local notation "R₀" => nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed

theorem nativeD5OriginalOldSameUExtReflected_middle_locallyFree
    (point : ∀ x : Y₀, ∃ (A : Y₀.Opens) (n : ℕ), x ∈ A ∧
      ∃ P : NativeActualChartFreeRetract U A (Fin n),
        ∀ (B : Y₀.Opens) (h : B ≤ A) (z : Fin n → chartRing B),
          P.inclusion B h (P.projection B h z) = z)
    (x : Y₀) :
    ∃ (A : Y₀.Opens) (n : ℕ), x ∈ A ∧
      ∃ P : NativeActualChartFreeRetract (R₀).middle A (Fin n),
        ∀ (B : Y₀.Opens) (h : B ≤ A) (z : Fin n → chartRing B),
          P.inclusion B h (P.projection B h z) = z := by
  classical
  obtain ⟨A, n, hx, P, free⟩ := point x
  obtain ⟨V, a, hV, hxV, sub⟩ := nativeD5OriginalOldTransportAnchorRefinement K x A hx
  let W := nativeD5OriginalOldOpenOfNative K V
  let Q := P.onSubopen sub
  have Qfree (B : Y₀.Opens) (h : B ≤ W) (z : Fin n → chartRing B) :
      Q.inclusion B h (Q.projection B h z) = z :=
    free B (h.trans sub) z
  obtain ⟨M, Mfree⟩ := nativeD5OriginalOldSameUExtReflected_middleFrame K U c closed V a hV Q
  let J := Fin n ⊕ Fin n
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact ⟨W, Fintype.card J, hxV, nativeActualChartFreeRetractReindex M e,
    nativeActualChartFreeRetractReindex_isFree M e (Mfree Qfree)⟩

#print axioms nativeD5OriginalOldSameUExtReflected_middle_locallyFree
end HigherReconstruction.D5ActualAffine
end
