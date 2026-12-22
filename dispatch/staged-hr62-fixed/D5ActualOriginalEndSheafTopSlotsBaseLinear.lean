import D5ActualOriginalEndSheafTopSlots
import D5ActualOriginalEndSheafTopSlotBaseLinear

/-! Same Cartan-linearity of the original global section comparison,
coordinatewise on the exact nonempty support. No new restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

def nativeD5OriginalEndSheafTopSlotsBaseModule
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules) (n : ℕ) :
    Module B (NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n) :=
  Module.compHom _ a

def nativeD5OriginalEndSheafTopSlotsLinearEquiv
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i)) (n : ℕ) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let E := nativeActualMeetEndModuleSheaf T
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ n) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T n
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    NativeD5OriginalCechSectionSlots K E ⊤ n ≃ₗ[B] Slots (NativeActualCechEndSlot U T) n := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let E := nativeActualMeetEndModuleSheaf T
  letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ n) :=
    nativeD5OriginalEndSheafTopSlotsBaseModule K a T n
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  let e := nativeD5OriginalEndSheafTopSlotsAddEquiv K a T point n
  let f : NativeD5OriginalCechSectionSlots K E ⊤ n →ₗ[B] Slots (NativeActualCechEndSlot U T) n :=
    { toFun := e
      map_add' x y := e.map_add x y
      map_smul' b x := by
        funext s
        exact nativeD5OriginalEndSheafTopSlotAddEquiv_baseSMul K a T point s.val
          (nativeD5OriginalEndSheafSupport_nonempty s) b (x s) }
  exact LinearEquiv.ofBijective f e.bijective

#print axioms nativeD5OriginalEndSheafTopSlotsBaseModule
#print axioms nativeD5OriginalEndSheafTopSlotsLinearEquiv
end HigherReconstruction.D5ActualAffine
end
