import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetector21
import Mathlib.RingTheory.Congruence.Defs

/-! Equality of all raw sandwiches under the same fixed detector is
itself a ring congruence on the actual raw algebra. The detector is
only linear: multiplicative compatibility follows by moving the
unchanged factor into a context, not by applying map_mul to it. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

abbrev RelativeCOSOrderedRawDetectorSandwich21 (i j : Slot.{0}) (n : ℤ)
    (x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) : Prop :=
  ∀ a b : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S),
    relativeCOSOrderedRawDetector21 S K i j n (a * x * b) =
      relativeCOSOrderedRawDetector21 S K i j n (a * y * b)

theorem relativeCOSOrderedRawDetector_sandwich_refl21 (i j : Slot.{0}) (n : ℤ)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    RelativeCOSOrderedRawDetectorSandwich21 S K i j n x x :=
  fun _ _ => rfl

theorem relativeCOSOrderedRawDetector_sandwich_symm21 (i j : Slot.{0}) (n : ℤ)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeCOSOrderedRawDetectorSandwich21 S K i j n x y) :
    RelativeCOSOrderedRawDetectorSandwich21 S K i j n y x :=
  fun a b => (h a b).symm

theorem relativeCOSOrderedRawDetector_sandwich_trans21 (i j : Slot.{0}) (n : ℤ)
    {x y z : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h₁ : RelativeCOSOrderedRawDetectorSandwich21 S K i j n x y)
    (h₂ : RelativeCOSOrderedRawDetectorSandwich21 S K i j n y z) :
    RelativeCOSOrderedRawDetectorSandwich21 S K i j n x z :=
  fun a b => (h₁ a b).trans (h₂ a b)

theorem relativeCOSOrderedRawDetector_sandwich_add21 (i j : Slot.{0}) (n : ℤ)
    {x y u v : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h₁ : RelativeCOSOrderedRawDetectorSandwich21 S K i j n x y)
    (h₂ : RelativeCOSOrderedRawDetectorSandwich21 S K i j n u v) :
    RelativeCOSOrderedRawDetectorSandwich21 S K i j n (x + u) (y + v) := by
  intro a b
  simp only [mul_add, add_mul, map_add, h₁ a b, h₂ a b]

theorem relativeCOSOrderedRawDetector_sandwich_mul21 (i j : Slot.{0}) (n : ℤ)
    {x y u v : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h₁ : RelativeCOSOrderedRawDetectorSandwich21 S K i j n x y)
    (h₂ : RelativeCOSOrderedRawDetectorSandwich21 S K i j n u v) :
    RelativeCOSOrderedRawDetectorSandwich21 S K i j n (x * u) (y * v) := by
  intro a b
  let ρ := relativeCOSOrderedRawDetector21 S K i j n
  calc
    ρ (a * (x * u) * b) = ρ ((a * x) * u * b) := by rw [mul_assoc a x u]
    _ = ρ ((a * x) * v * b) := h₂ (a * x) b
    _ = ρ ((a * y) * v * b) := by simpa only [mul_assoc] using h₁ a (v * b)
    _ = ρ (a * (y * v) * b) := by rw [mul_assoc a y v]

def relativeCOSOrderedRawDetector_sandwichCon21 (i j : Slot.{0}) (n : ℤ) :
    RingCon (RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) where
  r := RelativeCOSOrderedRawDetectorSandwich21 S K i j n
  iseqv := ⟨relativeCOSOrderedRawDetector_sandwich_refl21 S K i j n,
    fun h => relativeCOSOrderedRawDetector_sandwich_symm21 S K i j n h,
    fun h₁ h₂ => relativeCOSOrderedRawDetector_sandwich_trans21 S K i j n h₁ h₂⟩
  add' := fun h₁ h₂ => relativeCOSOrderedRawDetector_sandwich_add21 S K i j n h₁ h₂
  mul' := fun h₁ h₂ => relativeCOSOrderedRawDetector_sandwich_mul21 S K i j n h₁ h₂

#print axioms relativeCOSOrderedRawDetector_sandwich_refl21
#print axioms relativeCOSOrderedRawDetector_sandwich_symm21
#print axioms relativeCOSOrderedRawDetector_sandwich_trans21
#print axioms relativeCOSOrderedRawDetector_sandwich_add21
#print axioms relativeCOSOrderedRawDetector_sandwich_mul21
#print axioms relativeCOSOrderedRawDetector_sandwichCon21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
