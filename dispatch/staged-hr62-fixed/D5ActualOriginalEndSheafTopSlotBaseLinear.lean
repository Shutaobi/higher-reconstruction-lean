import D5ActualOriginalEndSheafTopSlot
import D5ActualOriginalCechTopWindowScalar
import D5ActualMeetEndSameTopScalar

/-! Same Cartan scalar on the actual nonempty original End-sheaf slot.
Both B-actions are restrictions of the same structure scalar map,
and the underlying equivalence is the already fixed section read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

abbrev NativeD5OriginalEndSheafGlobalMeetSlot (T : (literalSixChartScheme K).Modules)
    (s : Finset (Fin 6)) :=
  chartSections (⊤ : (literalSixChartScheme K).Opens)
    (nativeD5OriginalCechCoefficientSheaf K (nativeActualMeetEndModuleSheaf T) s)

def nativeD5OriginalEndSheafTopSlotBaseModule
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules) (s : Finset (Fin 6)) :
    Module B (NativeD5OriginalEndSheafGlobalMeetSlot K T s) :=
  Module.compHom _ a

theorem nativeD5OriginalEndSheafTopSlotAddEquiv_baseSMul
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (s : Finset (Fin 6)) (hs : s.Nonempty) (b : B)
    (x : NativeD5OriginalEndSheafGlobalMeetSlot K T s) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection U s
    let Y := NativeActualCechEndSlot U T s
    nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s hs
      (@SMul.smul B (NativeD5OriginalEndSheafGlobalMeetSlot K T s)
        (nativeD5OriginalEndSheafTopSlotBaseModule K a T s).toSMul b x) =
    @SMul.smul B Y (nativeActualEndOnOpenBaseModule a W T).toSMul b
      (nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s hs x) := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection U s
  let C := nativeD5OriginalCechCoefficientSheaf K T s
  let E := nativeActualMeetEndModuleSheaf T
  let Y := NativeActualCechEndSlot U T s
  letI : Algebra B (End C) := nativeActualGlobalEndBaseAlgebra a C
  letI : Algebra B Y := nativeActualEndOnOpenBaseAlgebra a W T
  let e : End C ≃ₐ[B] Y := nativeD5OriginalCechMeetEndAlgEquiv K a T point s hs
  let p : chartSections (nativeD5OriginalCechWindow K ⊤ s) E ≃+ End C :=
    nativeD5OriginalCechTopWindowAddEquiv K E s
  let y := p x
  let z := @SMul.smul ((literalSixChartScheme K).presheaf.obj (op W)) (End C)
    (nativeActualMeetEndOpenModule W T).toSMul (nativeActualOpenBaseScalar a W b) y
  have localRead : p ((a b) • x) = z :=
    nativeD5OriginalCechTopWindowAddEquiv_topScalar K E s (a b) x
  have baseRead : z = (b • y : End C) := nativeActualMeetEndOpenModule_baseSMul a W T b y
  change e (p ((a b) • x)) =
    @SMul.smul B Y (nativeActualEndOnOpenBaseModule a W T).toSMul b (e y)
  exact (congrArg e (localRead.trans baseRead)).trans (e.toLinearEquiv.map_smul b y)

#print axioms nativeD5OriginalEndSheafTopSlotBaseModule
#print axioms nativeD5OriginalEndSheafTopSlotAddEquiv_baseSMul
end HigherReconstruction.D5ActualAffine
end
