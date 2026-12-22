import D5ActualOriginalCechAnchorHPositive
import D5ActualOriginalCechAnchorAugmentationIdentity

/-! The separate anchor map C⁰(V) → Γ(V,T). Its input is the
singleton product factor, with sign +1. Its output is the actual
original T at the augmentation, not a degree-zero empty slot. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

def nativeD5OriginalCechAnchorSingletonIndex (a : Fin 6) : Intersection 6 0 :=
  ⟨insert a ∅, by simp⟩

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

def nativeD5OriginalCechAnchorSingletonSectionEquiv :
    chartSections V T ≃ₗ[chartRing V]
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T (nativeD5OriginalCechAnchorSingletonIndex a).val) := by
  let S := (nativeD5OriginalCechAnchorSingletonIndex a).val
  let A := nativeD5OriginalCechWindow K V S
  let e : A = V := (nativeD5OriginalCechAnchorSingletonWindow_iff_contained K V a).mpr h
  let F := T.val.presheaf
  let r : op V ⟶ op A := (homOfLE (show A ≤ V from inf_le_left)).op
  let p : op A ⟶ op V := (eqToHom e.symm).op
  let L : chartSections V T →ₗ[chartRing V]
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T S) :=
    ((nativeD5OriginalCechAugmentationLeg K T S).val.app (op V)).hom
  refine { toFun := L
           invFun := fun y => F.map p y
           left_inv := ?_
           right_inv := ?_
           map_add' := L.map_add
           map_smul' := L.map_smul }
  · intro x
    have read := (nativeD5OriginalCechAnchorAugmentationIdentity K T V a h x).2
    have epsilon : sign S a = 1 :=
      (nativeActualCechSign_insert_anchor (∅ : Finset (Fin 6)) a).trans (by simp)
    change sign S a • F.map p (L x) = x at read
    rw [epsilon, one_smul] at read
    exact read
  · intro y
    have read (x : chartSections V T) : L x = F.map r x :=
      nativeD5OriginalCechAugmentationLeg_sections K T S V x
    change L (F.map p y) = y
    rw [read]
    have same : p ≫ r = 𝟙 (op A) := Subsingleton.elim _ _
    have comp : F.map p ≫ F.map r = 𝟙 (F.obj (op A)) := by
      rw [← F.map_comp, same, F.map_id]
    exact congrArg (fun q : F.obj (op A) ⟶ F.obj (op A) => q y) comp

def nativeD5OriginalCechAnchorH_zero :
    NativeD5OriginalCechSectionSlots K T V 0 →ₗ[chartRing V] chartSections V T :=
  (nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a h).symm.toLinearMap.comp
    (LinearMap.proj (nativeD5OriginalCechAnchorSingletonIndex a))

theorem nativeD5OriginalCechAnchorH_zero_apply (c : NativeD5OriginalCechSectionSlots K T V 0) :
    nativeD5OriginalCechAnchorH_zero K T V a h c =
      T.val.presheaf.map
        (eqToHom ((nativeD5OriginalCechAnchorSingletonWindow_iff_contained K V a).mpr h).symm).op
        (c (nativeD5OriginalCechAnchorSingletonIndex a)) :=
  rfl

#print axioms nativeD5OriginalCechAnchorSingletonIndex
#print axioms nativeD5OriginalCechAnchorSingletonSectionEquiv
#print axioms nativeD5OriginalCechAnchorH_zero
#print axioms nativeD5OriginalCechAnchorH_zero_apply
end HigherReconstruction.D5ActualAffine
end
