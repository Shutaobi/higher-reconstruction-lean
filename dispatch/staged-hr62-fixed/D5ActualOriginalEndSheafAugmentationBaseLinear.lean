import D5ActualOriginalEndSheafCechAugmentation
import D5ActualOriginalEndSheafTopSlotsBaseLinear

/-! The actual global sections augmentation from the same original
End(T) is B-linear and is carried to the old augmented End row.
The function is the actual sheaf augmentation on the top-meet end. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

def nativeD5OriginalEndSheafTopAugmentationBase
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i)) :
    let E := nativeActualMeetEndModuleSheaf T
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ 0) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T 0
    End T →ₗ[B] NativeD5OriginalCechSectionSlots K E ⊤ 0 := by
  let E := nativeActualMeetEndModuleSheaf T
  let U := nativeD5OriginalSixOrderedAtlas K
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ 0) :=
    nativeD5OriginalEndSheafTopSlotsBaseModule K a T 0
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let e := nativeD5OriginalEndSheafTopSlotsLinearEquiv K a T point 0
  let i := (nativeActualCechOriginalAugmentation T U a).toLinearMap
  let j (f : End T) := nativeD5OriginalCechSectionAugmentation K E ⊤ (nativeActualMeetTopEndRingEquiv T f)
  have read (f : End T) : e (j f) = i f :=
    nativeD5OriginalEndSheafTopSlotsAddEquiv_augmentation K a T point f
  exact
    { toFun := j
      map_add' f g := by
        apply e.injective
        calc
          _ = i (f + g) := read (f + g)
          _ = i f + i g := i.map_add f g
          _ = e (j f) + e (j g) := congrArg₂ (fun x y : Slots (NativeActualCechEndSlot U T) 0 => x + y)
            (read f).symm (read g).symm
          _ = _ := (e.map_add (j f) (j g)).symm
      map_smul' b f := by
        apply e.injective
        calc
          _ = i (b • f) := read (b • f)
          _ = b • i f := i.map_smul b f
          _ = b • e (j f) := congrArg (fun x : Slots (NativeActualCechEndSlot U T) 0 => b • x)
            (read f).symm
          _ = _ := (e.map_smul b (j f)).symm }

theorem nativeD5OriginalEndSheafTopSlotsLinearEquiv_augmentation
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i)) :
    let E := nativeActualMeetEndModuleSheaf T
    let U := nativeD5OriginalSixOrderedAtlas K
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ 0) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T 0
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    (nativeD5OriginalEndSheafTopSlotsLinearEquiv K a T point 0).toLinearMap.comp
        (nativeD5OriginalEndSheafTopAugmentationBase K a T point) =
      (nativeActualCechOriginalAugmentation T U a).toLinearMap := by
  dsimp only
  apply LinearMap.ext
  intro f
  exact nativeD5OriginalEndSheafTopSlotsAddEquiv_augmentation K a T point f

#print axioms nativeD5OriginalEndSheafTopAugmentationBase
#print axioms nativeD5OriginalEndSheafTopSlotsLinearEquiv_augmentation
end HigherReconstruction.D5ActualAffine
end
