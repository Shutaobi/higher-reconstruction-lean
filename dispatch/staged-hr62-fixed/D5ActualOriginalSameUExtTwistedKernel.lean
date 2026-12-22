import D5ActualOriginalSameUExtTwistMorph
import D5ActualOriginalCechProductModuleMaps
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! The actual two-coordinate kernel of the twisted matrix on the
same original Čech module sheaves. Its projections satisfy the
two literal equations. This object is not yet asserted to be an
exact self-extension. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

local notation "C₀" => nativeD5OriginalCechProductModuleSheaf K T 0
local notation "C₁" => nativeD5OriginalCechProductModuleSheaf K T 1
local notation "d₀" => nativeD5OriginalCechModuleDifferential K T 0
local notation "L" => nativeD5OriginalSameUExtTwistMorph K T c

def nativeD5OriginalSameUExtTwistedBlock : C₀ ⨯ C₀ ⟶ C₁ ⨯ C₁ :=
  Limits.prod.lift ((Limits.prod.fst ≫ d₀) - (Limits.prod.snd ≫ L)) (Limits.prod.snd ≫ d₀)

theorem nativeD5OriginalSameUExtTwistedBlock_fst :
    nativeD5OriginalSameUExtTwistedBlock K T c ≫ Limits.prod.fst =
      (Limits.prod.fst ≫ d₀) - (Limits.prod.snd ≫ L) :=
  Limits.prod.lift_fst _ _

theorem nativeD5OriginalSameUExtTwistedBlock_snd :
    nativeD5OriginalSameUExtTwistedBlock K T c ≫ Limits.prod.snd = Limits.prod.snd ≫ d₀ :=
  Limits.prod.lift_snd _ _

abbrev nativeD5OriginalSameUExtTwistedKernel : (literalSixChartScheme K).Modules :=
  kernel (nativeD5OriginalSameUExtTwistedBlock K T c)

def nativeD5OriginalSameUExtTwistedKernel_fst : nativeD5OriginalSameUExtTwistedKernel K T c ⟶ C₀ :=
  kernel.ι (nativeD5OriginalSameUExtTwistedBlock K T c) ≫ Limits.prod.fst

def nativeD5OriginalSameUExtTwistedKernel_snd : nativeD5OriginalSameUExtTwistedKernel K T c ⟶ C₀ :=
  kernel.ι (nativeD5OriginalSameUExtTwistedBlock K T c) ≫ Limits.prod.snd

theorem nativeD5OriginalSameUExtTwistedKernel_left_eq :
    nativeD5OriginalSameUExtTwistedKernel_fst K T c ≫ d₀ =
      nativeD5OriginalSameUExtTwistedKernel_snd K T c ≫ L := by
  apply sub_eq_zero.mp
  let D := nativeD5OriginalSameUExtTwistedBlock K T c
  calc
    _ = kernel.ι D ≫ (D ≫ Limits.prod.fst) := by
      rw [nativeD5OriginalSameUExtTwistedBlock_fst]
      simp only [Preadditive.comp_sub, nativeD5OriginalSameUExtTwistedKernel_fst,
        nativeD5OriginalSameUExtTwistedKernel_snd, Category.assoc, D]
    _ = 0 := by rw [← Category.assoc, kernel.condition, zero_comp]

theorem nativeD5OriginalSameUExtTwistedKernel_right_zero :
    nativeD5OriginalSameUExtTwistedKernel_snd K T c ≫ d₀ = 0 := by
  rw [nativeD5OriginalSameUExtTwistedKernel_snd, Category.assoc,
    ← nativeD5OriginalSameUExtTwistedBlock_snd, ← Category.assoc, kernel.condition, zero_comp]

#print axioms nativeD5OriginalSameUExtTwistedBlock_fst
#print axioms nativeD5OriginalSameUExtTwistedBlock_snd
#print axioms nativeD5OriginalSameUExtTwistedKernel_left_eq
#print axioms nativeD5OriginalSameUExtTwistedKernel_right_zero
end HigherReconstruction.D5ActualAffine
end
