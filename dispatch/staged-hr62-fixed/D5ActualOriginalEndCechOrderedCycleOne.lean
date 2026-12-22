import D5ActualOriginalEndCechOrderedDifferentialLinear

/-! Compare cycles and the actual boundary relation in degree one
on the native same-End row and its strictly increasing tuple row.
Both differentials are the original signed restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T
local notation "dO" => nativeD5OriginalEndCechOrderedDifferentialLinear K T
local notation "eC" => nativeD5OriginalEndCechOrderedAddEquiv K T

def nativeD5OriginalEndCechOrderedCycleOne :
    LinearMap.ker (dN 1) ≃+ LinearMap.ker (dO 1) where
  toFun x := ⟨eC 1 x.val, LinearMap.mem_ker.mpr
    ((nativeD5OriginalEndCechOrderedDifferentialLinear_cycle_iff K T 1 x.val).mpr
      (LinearMap.mem_ker.mp x.property))⟩
  invFun y := ⟨(eC 1).symm y.val, LinearMap.mem_ker.mpr
    ((nativeD5OriginalEndCechOrderedDifferentialLinear_cycle_iff K T 1 ((eC 1).symm y.val)).mp
      (by
        rw [(eC 1).apply_symm_apply]
        exact LinearMap.mem_ker.mp y.property))⟩
  left_inv x := Subtype.ext ((eC 1).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((eC 1).apply_symm_apply y.val)
  map_add' x y := Subtype.ext ((eC 1).map_add x.val y.val)

theorem nativeD5OriginalEndCechOrderedCycleOne_val (x : LinearMap.ker (dN 1)) :
    (nativeD5OriginalEndCechOrderedCycleOne K T x).val = eC 1 x.val := rfl

abbrev nativeD5OriginalEndCechBoundarySubmoduleOne :
    Submodule (chartRing (⊤ : (literalSixChartScheme K).Opens)) (LinearMap.ker (dN 1)) :=
  (LinearMap.range (dN 0)).comap (LinearMap.ker (dN 1)).subtype

abbrev nativeD5OriginalEndCechOrderedBoundarySubmoduleOne :
    Submodule ℤ (LinearMap.ker (dO 1)) :=
  (LinearMap.range (dO 0)).comap (LinearMap.ker (dO 1)).subtype

theorem nativeD5OriginalEndCechOrderedCycleOne_boundary_iff (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndCechOrderedCycleOne K T x ∈
        nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T ↔
      x ∈ nativeD5OriginalEndCechBoundarySubmoduleOne K T := by
  change (nativeD5OriginalEndCechOrderedCycleOne K T x).val ∈ LinearMap.range (dO 0) ↔
    x.val ∈ LinearMap.range (dN 0)
  rw [nativeD5OriginalEndCechOrderedCycleOne_val, LinearMap.mem_range, LinearMap.mem_range]
  exact nativeD5OriginalEndCechOrderedDifferentialLinear_boundary_iff K T 0 x.val

theorem nativeD5OriginalEndCechOrderedCycleOne_relation (x y : LinearMap.ker (dN 1)) :
    (nativeD5OriginalEndCechBoundarySubmoduleOne K T).quotientRel x y ↔
      (nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T).quotientRel
        (nativeD5OriginalEndCechOrderedCycleOne K T x)
        (nativeD5OriginalEndCechOrderedCycleOne K T y) := by
  rw [Submodule.quotientRel_def, Submodule.quotientRel_def,
    ← (nativeD5OriginalEndCechOrderedCycleOne K T).map_sub]
  exact (nativeD5OriginalEndCechOrderedCycleOne_boundary_iff K T (x - y)).symm

#print axioms nativeD5OriginalEndCechOrderedCycleOne
#print axioms nativeD5OriginalEndCechOrderedCycleOne_val
#print axioms nativeD5OriginalEndCechOrderedCycleOne_boundary_iff
#print axioms nativeD5OriginalEndCechOrderedCycleOne_relation
end HigherReconstruction.D5ActualAffine
end
