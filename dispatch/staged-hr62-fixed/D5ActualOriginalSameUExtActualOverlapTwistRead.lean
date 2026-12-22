import D5ActualOriginalSameUExtQuotientArrow
import D5ActualOriginalSameUExtTwistInsidePairRead

/-! On an actual original pair, the first coordinates of an arbitrary
section of the literal twisted middle differ by the prescribed twist
of its actual q-value. The equation is read before choosing any local
or global splitting, and retains both the actual cover and signs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExt_actualOverlapTwistRead
    (s : Intersection 6 1) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ s.val)
    (w : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c)) :
    let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
    let x := (nativeD5OriginalSameUExtTwistedKernel_fst K T c).val.app (op V) w
    let y := (nativeD5OriginalSameUExtQuotient K T c).val.app (op V) w
    nativeD5OriginalCechSectionDifferential K T V 0 x s =
      nativeActualMeetSectionsIncl Ω V T
        (nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T (c s) y) := by
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let C₁ := nativeD5OriginalCechProductModuleSheaf K T 1
  let p₁ := nativeD5OriginalSameUExtTwistedKernel_fst K T c
  let q := nativeD5OriginalSameUExtQuotient K T c
  let a₀ := nativeD5OriginalCechModuleAugmentation K T
  let d₀ := nativeD5OriginalCechModuleDifferential K T 0
  let L := nativeD5OriginalSameUExtTwistMorph K T c
  let x : NativeD5OriginalCechSectionSlots K T V 0 := p₁.val.app (op V) w
  let y : chartSections V T := q.val.app (op V) w
  have hh : p₁ ≫ d₀ = (q ≫ a₀) ≫ L :=
    (nativeD5OriginalSameUExtTwistedKernel_left_eq K T c).trans
      (congrArg (fun g => g ≫ L) (nativeD5OriginalSameUExtQuotient_aug K T c).symm)
  have hx : (d₀.val.app (op V) x : NativeD5OriginalCechSectionSlots K T V 1) =
      L.val.app (op V) (a₀.val.app (op V) y) :=
    congrArg (fun f : E ⟶ C₁ => f.val.app (op V) w) hh
  have hy := nativeD5OriginalCechModuleAugmentation_sections K T V y
  have hL := (congrArg (fun z : NativeD5OriginalCechSectionSlots K T V 0 => L.val.app (op V) z) hy).trans
    (nativeD5OriginalSameUExtTwistMorph_sections K T c V (nativeD5OriginalCechSectionAugmentation K T V y))
  have hd : nativeD5OriginalCechSectionDifferential K T V 0 x =
      nativeD5OriginalSameUExtTwist K T c V (nativeD5OriginalCechSectionAugmentation K T V y) :=
    (nativeD5OriginalCechModuleDifferential_sections K T 0 V x).symm.trans (hx.trans hL)
  exact (congrArg (fun z : NativeD5OriginalCechSectionSlots K T V 1 => z s) hd).trans
    (nativeD5OriginalSameUExtTwist_insidePairRead K T c s V h y)

#print axioms nativeD5OriginalSameUExt_actualOverlapTwistRead
end HigherReconstruction.D5ActualAffine
end
