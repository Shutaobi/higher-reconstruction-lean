import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualOriginalCechAugmentationAllOpenCycles

/-! If an actual quotient witness in degree one has an original
coboundary as its cocycle, the quotient section comes from one
actual section of I. This uses degree-zero gluing only. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules}

theorem nativeD5OriginalCechCokernelGlobal_lift_of_boundary
    (V : (literalSixChartScheme K).Opens) (j : E ⟶ I)
    (z : chartSections V (cokernel j))
    (b : NativeD5OriginalCechSectionSlots K I V 0)
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (a : NativeD5OriginalCechSectionSlots K E V 0)
    (hz : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z)
    (hb : nativeD5OriginalCechSectionDifferential K I V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c)
    (ha : nativeD5OriginalCechSectionDifferential K E V 0 a = c) :
    ∃ x : chartSections V I, (cokernel.π j).val.app (op V) x = z := by
  let d := nativeD5OriginalCechSectionDifferential K I V 0
  let j₀ := nativeD5OriginalCechCochainsOnMorphism K j V 0
  let j₁ := nativeD5OriginalCechCochainsOnMorphism K j V 1
  let q := cokernel.π j
  let q₀ := nativeD5OriginalCechCochainsOnMorphism K q V 0
  let w := b - j₀ a
  have hJa : d (j₀ a) = j₁ c :=
    (nativeD5OriginalCechCochainsOnMorphism_differential K j V 0 a).symm.trans
      (congrArg (fun y : NativeD5OriginalCechSectionSlots K E V 1 => j₁ y) ha)
  have hwb : d b = j₁ c := hb
  have hclosed : d w = 0 := by
    calc
      _ = d b - d (j₀ a) := map_sub d b (j₀ a)
      _ = j₁ c - j₁ c := congrArg₂ (fun x y : NativeD5OriginalCechSectionSlots K I V 1 => x - y) hwb hJa
      _ = 0 := sub_self _
  have hqj : q₀ (j₀ a) = 0 := by
    calc
      _ = nativeD5OriginalCechCochainsOnMorphism K (j ≫ q) V 0 a :=
        (nativeD5OriginalCechCochainsOnMorphism_comp K V j q 0 a).symm
      _ = nativeD5OriginalCechCochainsOnMorphism K (0 : E ⟶ cokernel j) V 0 a :=
        congrArg (fun f : E ⟶ cokernel j => nativeD5OriginalCechCochainsOnMorphism K f V 0 a)
          (cokernel.condition j)
      _ = 0 := nativeD5OriginalCechCochainsOnMorphism_zero K V 0 a
  have hqW : q₀ w = nativeD5OriginalCechSectionAugmentation K (cokernel j) V z := by
    calc
      _ = q₀ b - q₀ (j₀ a) := map_sub q₀ b (j₀ a)
      _ = q₀ b := by rw [hqj, sub_zero]
      _ = _ := hz
  obtain ⟨x, hx, _⟩ := nativeD5OriginalCechSectionAugmentation_preimageUnique K I V w hclosed
  refine ⟨x, nativeD5OriginalCechSectionAugmentation_injective K (cokernel j) V ?_⟩
  calc
    _ = q₀ (nativeD5OriginalCechSectionAugmentation K I V x) :=
      (nativeD5OriginalCechCochainsOnMorphism_augmentation K V q x).symm
    _ = q₀ w := congrArg (fun y : NativeD5OriginalCechSectionSlots K I V 0 => q₀ y) hx
    _ = _ := hqW

#print axioms nativeD5OriginalCechCokernelGlobal_lift_of_boundary
end HigherReconstruction.D5ActualAffine
end
