import D5ActualOriginalCechCoefficientFaceComposition
import D5ActualOriginalCechSectionDifferential
import HigherReconstruction.D5GeoCechSquare

/-! Transport the frozen ordered two-face cancellation to the
actual differential on sections of the original T. Its strict
restriction family is the original coefficient restriction for
every support inclusion, not a choice of commuting faces. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechSectionDifferential_square (n : ℕ) :
    (nativeD5OriginalCechSectionDifferential K T V (n + 1)).comp
      (nativeD5OriginalCechSectionDifferential K T V n) = 0 := by
  letI : CommRing (chartRing V) :=
    show CommRing ((literalSixChartScheme K).presheaf.obj (op V) : Type u) from inferInstance
  let E := NativeD5OriginalCechSectionCoefficient K T V
  letI : ∀ s, AddCommGroup (E s) := fun s =>
    show AddCommGroup (chartSections V (nativeD5OriginalCechCoefficientSheaf K T s)) from inferInstance
  letI : ∀ s, Module (chartRing V) (E s) := fun s =>
    show Module (chartRing V) (chartSections V (nativeD5OriginalCechCoefficientSheaf K T s)) from inferInstance
  let R : StrictRestrictions (B := chartRing V) (E := E) :=
    { restrict := fun {s t} p => ((nativeD5OriginalCechCoefficientFace K T p).val.app (op V)).hom
      trans := fun {s t w} p q x => nativeD5OriginalCechCoefficientFace_comp_sections K T V p q x }
  have same (k : ℕ) (c : NativeD5OriginalCechSectionSlots K T V k) :
      nativeD5OriginalCechSectionDifferential K T V k c = delta R.edges k c := by
    funext s
    exact (nativeD5OriginalCechSectionDifferential_apply K T V k c s).trans
      (delta_apply R.edges k c s).symm
  apply LinearMap.ext
  intro c
  calc
    _ = nativeD5OriginalCechSectionDifferential K T V (n + 1)
        (nativeD5OriginalCechSectionDifferential K T V n c) := rfl
    _ = delta R.edges (n + 1) (nativeD5OriginalCechSectionDifferential K T V n c) := same _ _
    _ = delta R.edges (n + 1) (delta R.edges n c) :=
      congrArg (fun z : NativeD5OriginalCechSectionSlots K T V (n + 1) => delta R.edges (n + 1) z)
        (same n c)
    _ = _ := DFunLike.congr_fun (StrictRestrictions.delta_square R n) c

#print axioms nativeD5OriginalCechSectionDifferential_square
end HigherReconstruction.D5ActualAffine
end
