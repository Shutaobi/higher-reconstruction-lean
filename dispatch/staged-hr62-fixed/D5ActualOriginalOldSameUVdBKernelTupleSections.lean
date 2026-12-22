import D5ActualModuleKernelSectionLinearEquiv
import D5ActualOriginalCechStacksAllTupleDrop
import D5ActualOriginalOldSameUVdBFiniteEvalKernelTupleTwo

/-! On every actual Fin6 tuple, the VdB coefficient is the section
kernel of the real finite evaluation. This compatibility is for
the original face arrows, including tuples with repetitions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
variable (p : Fin r → (nativeD5OriginalChosenBundleOnLiteralSix K U ⟶
  nativeStructureModule (literalSixChartScheme K)))

local notation "Φ" => nativeActualFunctionalFiniteEvaluation p
local notation "Q" => kernel Φ

def nativeD5OriginalOldSameUVdBKernelTupleSectionEquiv
    {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    let W := nativeD5OriginalCechTupleOpen K t
    chartSections W Q ≃ₗ[chartRing W] LinearMap.ker (Φ.val.app (op W)).hom :=
  nativeActualModuleKernel_sectionEquiv Φ (nativeD5OriginalCechTupleOpen K t)

theorem nativeD5OriginalOldSameUVdBKernelTupleSectionEquiv_drop
    {n : ℕ} (t : Fin ((n + 1) + 1) → Fin 6) (j : Fin ((n + 1) + 1))
    (x : chartSections (nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove)) Q) :
    let d := nativeD5OriginalCechAllTupleDrop K t j
    (nativeD5OriginalOldSameUVdBKernelTupleSectionEquiv K U p t
      (Q.val.map d.op x)).val =
    (nativeActualFunctionalFiniteSource (nativeD5OriginalChosenBundleOnLiteralSix K U) r).val.map d.op
      (nativeD5OriginalOldSameUVdBKernelTupleSectionEquiv K U p (t ∘ j.succAbove) x).val := by
  let d := nativeD5OriginalCechAllTupleDrop K t j
  have inc : nativeD5OriginalCechTupleOpen K t ≤
      nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove) := leOfHom d
  have hd : homOfLE inc = d := Subsingleton.elim _ _
  have h := nativeActualModuleKernel_sectionEquiv_restrict Φ inc x
  rw [hd] at h
  exact h

#print axioms nativeD5OriginalOldSameUVdBKernelTupleSectionEquiv
#print axioms nativeD5OriginalOldSameUVdBKernelTupleSectionEquiv_drop
end HigherReconstruction.D5ActualAffine
end
