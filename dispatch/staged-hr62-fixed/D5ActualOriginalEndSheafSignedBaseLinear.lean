import D5ActualOriginalEndSheafTopSlotsBaseLinear
import D5ActualOriginalEndSheafSignedComparison

/-! The native old signed Čech differential, linear over the actual
Cartan scalar after restricting the genuine structure-sheaf action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

def nativeD5OriginalEndSheafTopDifferentialBase
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules) (n : ℕ) :
    let E := nativeActualMeetEndModuleSheaf T
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ n) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T n
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ (n+1)) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T (n+1)
    NativeD5OriginalCechSectionSlots K E ⊤ n →ₗ[B] NativeD5OriginalCechSectionSlots K E ⊤ (n+1) := by
  let E := nativeActualMeetEndModuleSheaf T
  letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ n) :=
    nativeD5OriginalEndSheafTopSlotsBaseModule K a T n
  letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ (n+1)) :=
    nativeD5OriginalEndSheafTopSlotsBaseModule K a T (n+1)
  let d := nativeD5OriginalCechSectionDifferential K E ⊤ n
  exact { toFun := d, map_add' := d.map_add, map_smul' b x := d.map_smul (a b) x }

theorem nativeD5OriginalEndSheafTopSlotsLinearEquiv_delta
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i)) (n : ℕ) :
    let E := nativeActualMeetEndModuleSheaf T
    let U := nativeD5OriginalSixOrderedAtlas K
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ n) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T n
    letI : Module B (NativeD5OriginalCechSectionSlots K E ⊤ (n+1)) :=
      nativeD5OriginalEndSheafTopSlotsBaseModule K a T (n+1)
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    let R := (nativeD5OriginalSixLocalizedFaces K T point).nonemptyRestrictions a
    (nativeD5OriginalEndSheafTopSlotsLinearEquiv K a T point (n+1)).toLinearMap.comp
        (nativeD5OriginalEndSheafTopDifferentialBase K a T n) =
      (delta R.asStrict.edges n).comp (nativeD5OriginalEndSheafTopSlotsLinearEquiv K a T point n).toLinearMap := by
  dsimp only
  apply LinearMap.ext
  intro x
  exact nativeD5OriginalEndSheafTopSlotsAddEquiv_delta K a T point n x

#print axioms nativeD5OriginalEndSheafTopDifferentialBase
#print axioms nativeD5OriginalEndSheafTopSlotsLinearEquiv_delta
end HigherReconstruction.D5ActualAffine
end
