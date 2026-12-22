import D5ActualOriginalCechEndActionDifferential

/-! With the actual original End cochain fixed, its action is linear
in the section of the same bundle. The scalar in each slot is the
one restricted to its original meet, not an independent action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechEndActionSlotsLinear (n : ℕ)
    (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V n) :
    chartSections V T →ₗ[chartRing V] NativeD5OriginalCechSectionSlots K T V n where
  toFun x := nativeD5OriginalCechEndActionSlots K T V n x b
  map_add' := by
    intro x y
    funext s
    let W := nativeD5OriginalCechWindow K V s.val
    letI : Module (chartRing V) (chartSections W T) := nativeActualSectionModule V W inf_le_left T
    let r : chartSections V T →ₗ[chartRing V] chartSections W T :=
      nativeActualSectionsRestriction V W inf_le_left T
    let E : End (nativeActualMeetCoefficientSheaf W T) := b s
    let e := nativeActualMeetInsideEndRead W W le_rfl T E
    have hv (z : chartSections V T) :
        nativeD5OriginalCechEndActionSlots K T V n z b s = e (r z) :=
      nativeActualMeetEndValueAtRestrictedSection_apply V W inf_le_left T z E
    change nativeD5OriginalCechEndActionSlots K T V n (x + y) b s =
      nativeD5OriginalCechEndActionSlots K T V n x b s + nativeD5OriginalCechEndActionSlots K T V n y b s
    rw [hv (x + y), hv x, hv y, r.map_add, e.map_add]
  map_smul' := by
    intro a x
    funext s
    let W := nativeD5OriginalCechWindow K V s.val
    letI : Module (chartRing V) (chartSections W T) := nativeActualSectionModule V W inf_le_left T
    let r : chartSections V T →ₗ[chartRing V] chartSections W T :=
      nativeActualSectionsRestriction V W inf_le_left T
    let E : End (nativeActualMeetCoefficientSheaf W T) := b s
    let e := nativeActualMeetInsideEndRead W W le_rfl T E
    let ρ : chartRing V →+* chartRing W :=
      ((literalSixChartScheme K).ringCatSheaf.val.map (homOfLE (show W ≤ V from inf_le_left)).op).hom
    have hv (z : chartSections V T) :
        nativeD5OriginalCechEndActionSlots K T V n z b s = e (r z) :=
      nativeActualMeetEndValueAtRestrictedSection_apply V W inf_le_left T z E
    let y : chartSections W T := nativeD5OriginalCechEndActionSlots K T V n x b s
    let a' : chartRing W := ρ a
    change nativeD5OriginalCechEndActionSlots K T V n (a • x) b s = (a' • y : chartSections W T)
    have hr : (r (a • x) : chartSections W T) = (a' • r x : chartSections W T) :=
      r.map_smul a x
    exact (hv (a • x)).trans ((congrArg (fun z : chartSections W T => e z) hr).trans
      ((e.map_smul a' (r x)).trans
        (congrArg (fun z : chartSections W T => (a' • z : chartSections W T)) (hv x).symm)))

theorem nativeD5OriginalCechEndActionSlotsLinear_apply (n : ℕ)
    (b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) V n)
    (x : chartSections V T) :
    nativeD5OriginalCechEndActionSlotsLinear K T V n b x =
      nativeD5OriginalCechEndActionSlots K T V n x b := rfl

#print axioms nativeD5OriginalCechEndActionSlotsLinear
#print axioms nativeD5OriginalCechEndActionSlotsLinear_apply
end HigherReconstruction.D5ActualAffine
end
