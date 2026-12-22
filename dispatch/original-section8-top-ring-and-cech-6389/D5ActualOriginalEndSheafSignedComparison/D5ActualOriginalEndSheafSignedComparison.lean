import D5ActualOriginalEndSheafTopSlots
import D5ActualOriginalEndSheafTopFace
import D5ActualOriginalCechSectionDifferential

/-! The genuine global sections differential on the original End
sheaf is the old signed ordered End differential. Exactly the same
nonempty face is used in each summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

theorem nativeD5OriginalEndSheafTopSlotsAddEquiv_delta
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n) :
    let E := nativeActualMeetEndModuleSheaf T
    let U := nativeD5OriginalSixOrderedAtlas K
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    let R := (nativeD5OriginalSixLocalizedFaces K T point).nonemptyRestrictions a
    nativeD5OriginalEndSheafTopSlotsAddEquiv K a T point (n+1)
      (nativeD5OriginalCechSectionDifferential K E ⊤ n c) =
      delta R.asStrict.edges n (nativeD5OriginalEndSheafTopSlotsAddEquiv K a T point n c) := by
  let E := nativeActualMeetEndModuleSheaf T
  let U := nativeD5OriginalSixOrderedAtlas K
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  let P := nativeD5OriginalSixLocalizedFaces K T point
  let R := P.nonemptyRestrictions a
  let e (n : ℕ) := nativeD5OriginalEndSheafTopSlotsAddEquiv K a T point n
  funext s
  let φ := nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s.val
    (nativeD5OriginalEndSheafSupport_nonempty s)
  change φ (nativeD5OriginalCechSectionDifferential K E ⊤ n c s) =
    delta R.asStrict.edges n (e n c) s
  calc
    _ = φ (∑ i : Face s.val, sign s.val i.val •
        E.val.map (nativeD5OriginalCechWindow_restriction K ⊤ (Finset.erase_subset i.val s.val)).op
          (c (face s i))) :=
      congrArg φ (nativeD5OriginalCechSectionDifferential_apply_actualWindow K E ⊤ n c s)
    _ = ∑ i : Face s.val, sign s.val i.val • φ
        (E.val.map (nativeD5OriginalCechWindow_restriction K ⊤ (Finset.erase_subset i.val s.val)).op
          (c (face s i))) := by simp only [map_sum, map_zsmul]
    _ = _ := by
      rw [delta_apply]
      apply Finset.sum_congr rfl
      intro i _
      let hs := nativeD5OriginalEndSheafSupport_nonempty (face s i)
      let h := Finset.erase_subset i.val s.val
      have oldRead : R.asStrict.edges s.val i (e n c (face s i)) =
          (P.face hs h).map (e n c (face s i)) :=
        R.original_delta_only_nonempty n (e n c) s i
      have read := nativeD5OriginalEndSheafTopSlotAddEquiv_face K a T point hs h (c (face s i))
      exact congrArg (fun z : NativeActualCechEndSlot U T s.val => sign s.val i.val • z)
        (read.symm.trans oldRead.symm)

#print axioms nativeD5OriginalEndSheafTopSlotsAddEquiv_delta
end HigherReconstruction.D5ActualAffine
end
