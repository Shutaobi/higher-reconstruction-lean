import D5ActualOriginalEndSheafTopPositiveCoh
import D5ActualOriginalEndSheafSignedComparison

/-! At each actual degree, transport exactness across the checked
signed comparison. The source is the real End-sheaf section complex;
the target is the original B-linear Čech row, not a new differential. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open NativeActualCechLocalizedFaces
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]
variable (T : (literalSixChartScheme K).Modules)
variable (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
variable (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))

theorem nativeD5OriginalEndSheafTopPositive_exact_on_original (n : ℕ)
    (h : Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T n)) :
    let U := nativeD5OriginalSixOrderedAtlas K
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    let r := ((nativeD5OriginalSixLocalizedFaces K T point).nonemptyRestrictions a).asStrict.edges
    Function.Exact (delta r n) (delta r (n + 1)) := by
  let U := nativeD5OriginalSixOrderedAtlas K
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  let P := nativeD5OriginalSixLocalizedFaces K T point
  let r := (P.nonemptyRestrictions a).asStrict.edges
  let E := nativeActualMeetEndModuleSheaf T
  let e (j : ℕ) := nativeD5OriginalEndSheafTopSlotsAddEquiv K a T point j
  have cmp (j : ℕ) (x : NativeD5OriginalCechSectionSlots K E ⊤ j) :
      e (j + 1) (nativeD5OriginalEndSheafTopDifferential K T j x) = delta r j (e j x) :=
    nativeD5OriginalEndSheafTopSlotsAddEquiv_delta K a T point j x
  have he := nativeD5OriginalEndSheafTopDifferential_exact_of_positive K T n h
  change Function.Exact (delta r n) (delta r (n + 1))
  intro x
  constructor
  · intro hx
    let y := (e (n + 1)).symm x
    have hy : e (n + 1) y = x := (e (n + 1)).apply_symm_apply x
    have hz : nativeD5OriginalEndSheafTopDifferential K T (n + 1) y = 0 := by
      apply (e ((n + 1) + 1)).injective
      calc
        _ = delta r (n + 1) (e (n + 1) y) := cmp (n + 1) y
        _ = 0 := by rw [hy, hx]
        _ = _ := (e ((n + 1) + 1)).map_zero.symm
    obtain ⟨v, hv⟩ := (he y).mp hz
    exact ⟨e n v, ((cmp n v).symm.trans
      (congrArg (fun z : NativeD5OriginalCechSectionSlots K E ⊤ (n + 1) => e (n + 1) z) hv)).trans hy⟩
  · rintro ⟨v, rfl⟩
    exact DFunLike.congr_fun (P.actualCech_delta_square a n) v

#print axioms nativeD5OriginalEndSheafTopPositive_exact_on_original
end HigherReconstruction.D5ActualAffine
end
