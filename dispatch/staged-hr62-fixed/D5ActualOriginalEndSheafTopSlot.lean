import D5ActualMeetEndModuleSheaf
import D5ActualOriginalCechTopWindowAddEquiv
import D5ActualOriginalCechMeetEndAlgIso

/-! The genuine End sheaf has the original localized End as a
section on each nonempty original affine face, after the actual
top-window transport. There is no such assertion for the empty face. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

def nativeD5OriginalEndSheafTopSlotAddEquiv
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    chartSections (nativeD5OriginalCechWindow K ⊤ s) (nativeActualMeetEndModuleSheaf T) ≃+
      NativeActualCechEndSlot (nativeD5OriginalSixOrderedAtlas K) T s := by
  let A := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection A s
  let C := nativeD5OriginalCechCoefficientSheaf K T s
  let E := nativeActualMeetEndModuleSheaf T
  letI : Algebra B (End C) := nativeActualGlobalEndBaseAlgebra a C
  letI : Algebra B (NativeActualCechEndSlot A T s) := nativeActualEndOnOpenBaseAlgebra a W T
  let p : chartSections (nativeD5OriginalCechWindow K ⊤ s) E ≃+ End C :=
    nativeD5OriginalCechTopWindowAddEquiv K E s
  let e : End C ≃ₐ[B] NativeActualCechEndSlot A T s :=
    nativeD5OriginalCechMeetEndAlgEquiv K a T point s hs
  exact p.trans e.toRingEquiv.toAddEquiv

theorem nativeD5OriginalEndSheafTopSlotAddEquiv_apply
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (s : Finset (Fin 6)) (hs : s.Nonempty)
    (x : chartSections (nativeD5OriginalCechWindow K ⊤ s) (nativeActualMeetEndModuleSheaf T)) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s hs x =
      nativeActualMeetInsideEndRead W W le_rfl T
        (nativeD5OriginalCechTopWindowAddEquiv K (nativeActualMeetEndModuleSheaf T) s x) := rfl

#print axioms nativeD5OriginalEndSheafTopSlotAddEquiv
#print axioms nativeD5OriginalEndSheafTopSlotAddEquiv_apply
end HigherReconstruction.D5ActualAffine
end
