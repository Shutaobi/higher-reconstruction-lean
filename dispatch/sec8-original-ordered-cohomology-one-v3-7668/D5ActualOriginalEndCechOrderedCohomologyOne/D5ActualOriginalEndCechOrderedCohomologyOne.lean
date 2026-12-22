import D5ActualOriginalEndCechOrderedCycleOne

/-! The actual degree-one cohomology comparison. It is induced on
the two existing cocycle quotients by the original increasing-tuple
evaluation in degree one. No vanishing, comparison with all tuples,
or derived global-section identification is presumed. -/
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
local notation "D₁" => nativeD5OriginalEndCechBoundarySubmoduleOne K T
local notation "D₂" => nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T
local notation "eZ" => nativeD5OriginalEndCechOrderedCycleOne K T

local instance : AddCommGroup (nativeD5OriginalEndSheafTopPositiveCoh K T 0) := by
  change AddCommGroup (LinearMap.ker (dN 1) ⧸ D₁)
  infer_instance

local instance : AddCommGroup (nativeD5OriginalEndCechOrderedPositiveCoh K T 0) := by
  change AddCommGroup (LinearMap.ker (dO 1) ⧸ D₂)
  infer_instance

def nativeD5OriginalEndCechOrderedDegreeOneEquiv :
    nativeD5OriginalEndSheafTopPositiveCoh K T 0 ≃+
      nativeD5OriginalEndCechOrderedPositiveCoh K T 0 := by
  change (LinearMap.ker (dN 1) ⧸ D₁) ≃+ (LinearMap.ker (dO 1) ⧸ D₂)
  let F : (LinearMap.ker (dN 1) ⧸ D₁) ≃ (LinearMap.ker (dO 1) ⧸ D₂) :=
    @Quotient.congr _ _ (Submodule.quotientRel D₁) (Submodule.quotientRel D₂)
      (eZ).toEquiv (nativeD5OriginalEndCechOrderedCycleOne_relation K T)
  have hread (x : LinearMap.ker (dN 1)) :
      F (Submodule.Quotient.mk (p := D₁) x) =
        Submodule.Quotient.mk (p := D₂) (eZ x) := rfl
  refine { F with map_add' := ?_ }
  intro x y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D₁ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective D₁ y
  have hm : Submodule.Quotient.mk (p := D₁) x + Submodule.Quotient.mk y =
      Submodule.Quotient.mk (x + y) := rfl
  calc
    _ = F (Submodule.Quotient.mk (x + y)) := congrArg F hm
    _ = Submodule.Quotient.mk (eZ (x + y)) := hread (x + y)
    _ = _ := by rw [(eZ).map_add, Submodule.Quotient.mk_add, hread x, hread y]

theorem nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndCechOrderedDegreeOneEquiv K T (Submodule.Quotient.mk (p := D₁) x) =
      Submodule.Quotient.mk (p := D₂) (eZ x) := rfl

#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv
#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk
end HigherReconstruction.D5ActualAffine
end
