import D5ActualOriginalCechAnchorHZero
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! The present-anchor degree-zero branch on a fixed original window.
The support has cardinality one, so the actual augmented leg is the
one whose inverse H₀ picks. The H₁ summand is zero at this support
regardless of the given degree-one input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeD5OriginalCechDegreeZeroIndex_eq_anchor
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∈ s.val) :
    s = nativeD5OriginalCechAnchorSingletonIndex a := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show s.val.card = 1 from s.property)
  have e : a = b := Finset.mem_singleton.mp (hb ▸ ha)
  apply Subtype.ext
  calc
    s.val = {b} := hb
    _ = {a} := congrArg (fun j : Fin 6 => ({j} : Finset (Fin 6))) e.symm
    _ = (nativeD5OriginalCechAnchorSingletonIndex a).val := by
      simp [nativeD5OriginalCechAnchorSingletonIndex]

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_degreeZero_presentLeg
    (c : NativeD5OriginalCechSectionSlots K T V 0) (s : Intersection 6 0) (ha : a ∈ s.val) :
    (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V)
        (nativeD5OriginalCechAnchorH_zero K T V a h c) = c s := by
  have e := nativeD5OriginalCechDegreeZeroIndex_eq_anchor s a ha
  subst s
  exact (nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a h).apply_symm_apply
    (c (nativeD5OriginalCechAnchorSingletonIndex a))

theorem nativeD5OriginalCechAnchor_degreeZero_presentBranch
    (c : NativeD5OriginalCechSectionSlots K T V 0) (y : NativeD5OriginalCechSectionSlots K T V 1)
    (s : Intersection 6 0) (ha : a ∈ s.val) :
    let z : chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val) :=
      (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V)
        (nativeD5OriginalCechAnchorH_zero K T V a h c)
    z + nativeD5OriginalCechAnchorH_positive K T V a h 0 y s = c s := by
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let z : Out := (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V)
    (nativeD5OriginalCechAnchorH_zero K T V a h c)
  have hit : z = c s := nativeD5OriginalCechAnchor_degreeZero_presentLeg K T V a h c s ha
  have zero : nativeD5OriginalCechAnchorH_positive K T V a h 0 y s = (0 : Out) :=
    nativeD5OriginalCechAnchorH_positive_apply_present K T V a h 0 y s ha
  exact (congrArg (fun w : Out => z + w) zero).trans ((add_zero z).trans hit)

#print axioms nativeD5OriginalCechDegreeZeroIndex_eq_anchor
#print axioms nativeD5OriginalCechAnchor_degreeZero_presentLeg
#print axioms nativeD5OriginalCechAnchor_degreeZero_presentBranch
end HigherReconstruction.D5ActualAffine
end
