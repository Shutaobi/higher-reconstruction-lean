import D5ActualOriginalEndCechOrderedCycleOne

/-! In the actual strictly increasing original End cochains, d⁰ maps
into the literal kernel of d¹. Its range is the existing boundary
submodule used by the raw degree-one quotient. No lifted constants
or vanishing hypotheses are used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "O" => NativeD5OriginalEndCechOrderedSlots K T
local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T
local notation "dO" => nativeD5OriginalEndCechOrderedDifferentialLinear K T
local notation "e" => nativeD5OriginalEndCechOrderedAddEquiv K T

theorem nativeD5OriginalEndCechOrderedSquareAtOne (x : O 0) :
    dO 1 (dO 0 x) = 0 := by
  obtain ⟨b, rfl⟩ := (e 0).surjective x
  have hn : dN 1 (dN 0 b) = 0 :=
    DFunLike.congr_fun
      (nativeD5OriginalCechSectionDifferential_square K (nativeActualMeetEndModuleSheaf T) ⊤ 0) b
  calc
    _ = dO 1 (e 1 (dN 0 b)) :=
      congrArg (fun y : O 1 => dO 1 y)
        (nativeD5OriginalEndCechOrderedDifferentialLinear_cochain K T 0 b)
    _ = 0 := (nativeD5OriginalEndCechOrderedDifferentialLinear_cycle_iff K T 1 (dN 0 b)).mpr hn

def nativeD5OriginalEndCechOrderedBoundaryToCyclesOne :
    O 0 →ₗ[ℤ] LinearMap.ker (dO 1) :=
  LinearMap.codRestrict (LinearMap.ker (dO 1)) (dO 0) (fun b =>
    LinearMap.mem_ker.mpr (nativeD5OriginalEndCechOrderedSquareAtOne K T b))

theorem nativeD5OriginalEndCechOrderedBoundaryToCyclesOne_val (b : O 0) :
    (nativeD5OriginalEndCechOrderedBoundaryToCyclesOne K T b).val = dO 0 b := rfl

theorem nativeD5OriginalEndCechOrderedBoundaryToCyclesOne_range :
    LinearMap.range (nativeD5OriginalEndCechOrderedBoundaryToCyclesOne K T) =
      nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T := by
  ext z
  change (∃ b, nativeD5OriginalEndCechOrderedBoundaryToCyclesOne K T b = z) ↔
    (∃ b, dO 0 b = (z : O 1))
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

#print axioms nativeD5OriginalEndCechOrderedSquareAtOne
#print axioms nativeD5OriginalEndCechOrderedBoundaryToCyclesOne
#print axioms nativeD5OriginalEndCechOrderedBoundaryToCyclesOne_val
#print axioms nativeD5OriginalEndCechOrderedBoundaryToCyclesOne_range
end HigherReconstruction.D5ActualAffine
end
