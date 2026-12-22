import D5ActualOriginalSameUExtAnchorInclusionRetract
import D5ActualOriginalSameUExtOrdinaryExactSequence
import D5ActualOriginalSameUExtAnchoredQuotientSections
import D5ActualModuleSelfExtensionKernelSections

/-! On one original anchor the same twisted middle has genuine
two-coordinate sections. The first coordinate uses the literal
first singleton and the second is the existing q. No choice of
frame, oldSplit, or global split is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
variable (V : (literalSixChartScheme K).Opens) (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)

local notation "E" => nativeD5OriginalSameUExtTwistedKernel K T c

def nativeD5OriginalSameUExtAnchorCoordinates :
    chartSections V E →ₗ[chartRing V] chartSections V T × chartSections V T :=
  (nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha).prod
    ((nativeD5OriginalSameUExtQuotient K T c).val.app (op V)).hom

theorem nativeD5OriginalSameUExtAnchorCoordinates_bijective
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0) :
    Function.Bijective (nativeD5OriginalSameUExtAnchorCoordinates K T c V a ha) := by
  let A := chartSections V T
  let M := nativeD5OriginalSameUExtTwistedKernel K T c
  let B := chartSections V M
  let R := chartRing V
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T c closed
  let i : A →ₗ[R] B := ((nativeD5OriginalSameUExtInclusion K T c).val.app (op V)).hom
  let q : B →ₗ[R] A := ((nativeD5OriginalSameUExtQuotient K T c).val.app (op V)).hom
  let r : B →ₗ[R] A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha
  have hr (x : A) : r (i x) = x :=
    nativeD5OriginalSameUExtAnchorInclusionRetract_inclusion K T c V a ha x
  have hk (z : B) : q z = 0 ↔ ∃ x : A, i x = z :=
    NativeActualModuleSelfExtension.section_kernel_iff S (op V) z
  have hs : Function.Surjective q :=
    nativeD5OriginalSameUExtQuotient_anchored_sectionSurjective K T c closed V a ha
  change Function.Bijective (r.prod q)
  constructor
  · intro z z' h
    have h₁ : r z = r z' := congrArg Prod.fst h
    have h₂ : q z = q z' := congrArg Prod.snd h
    have hqz : q (z - z') = 0 := (map_sub q z z').trans (sub_eq_zero.mpr h₂)
    obtain ⟨x, hx⟩ := (hk (z - z')).mp hqz
    have hzr : r (z - z') = 0 := (map_sub r z z').trans (sub_eq_zero.mpr h₁)
    have hx0 : x = 0 := (hr x).symm.trans
      ((congrArg (fun w : B => r w) hx).trans hzr)
    exact sub_eq_zero.mp
      (hx.symm.trans ((congrArg (fun t : A => i t) hx0).trans (map_zero i)))
  · intro y
    obtain ⟨z, hz⟩ := hs y.2
    have hqi (x : A) : q (i x) = 0 := (hk (i x)).mpr ⟨x, rfl⟩
    refine ⟨z + i (y.1 - r z), ?_⟩
    apply Prod.ext
    · change r (z + i (y.1 - r z)) = y.1
      rw [map_add, hr, add_comm (r z), sub_add_cancel]
    · change q (z + i (y.1 - r z)) = y.2
      rw [map_add, hqi, add_zero, hz]

def nativeD5OriginalSameUExtAnchorCoordinatesEquiv
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0) :
    chartSections V E ≃ₗ[chartRing V] chartSections V T × chartSections V T :=
  LinearEquiv.ofBijective (nativeD5OriginalSameUExtAnchorCoordinates K T c V a ha)
    (nativeD5OriginalSameUExtAnchorCoordinates_bijective K T c V a ha closed)

#print axioms nativeD5OriginalSameUExtAnchorCoordinates
#print axioms nativeD5OriginalSameUExtAnchorCoordinates_bijective
#print axioms nativeD5OriginalSameUExtAnchorCoordinatesEquiv
end HigherReconstruction.D5ActualAffine
end
