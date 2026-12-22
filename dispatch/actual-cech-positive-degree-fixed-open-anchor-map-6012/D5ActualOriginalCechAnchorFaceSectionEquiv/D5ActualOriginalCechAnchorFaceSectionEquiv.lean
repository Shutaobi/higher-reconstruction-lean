import D5ActualOriginalCechCoefficientFace

/-! On an actual open V contained in its anchor chart, the actual
coefficient face for inserting that label is invertible on sections,
linearly over the actual Γ(V,O). The inverse is the original T's
restriction along the equality of windows, not an arbitrary inverse. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

def nativeD5OriginalCechAnchorFaceSectionEquiv (s : Finset (Fin 6)) :
    chartSections V (nativeD5OriginalCechCoefficientSheaf K T s) ≃ₗ[chartRing V]
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T (insert a s)) := by
  let S := insert a s
  let A := nativeD5OriginalCechWindow K V s
  let B := nativeD5OriginalCechWindow K V S
  let e : B = A := nativeD5OriginalCechWindow_anchor_open K V a h s
  let f : op A ⟶ op B := (nativeD5OriginalCechWindow_restriction K V (Finset.subset_insert a s)).op
  let p : op B ⟶ op A := (eqToHom e.symm).op
  let F := T.val.presheaf
  let L : chartSections V (nativeD5OriginalCechCoefficientSheaf K T s) →ₗ[chartRing V]
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T S) :=
    ((nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s)).val.app (op V)).hom
  have read (x : chartSections V (nativeD5OriginalCechCoefficientSheaf K T s)) :
      L x = F.map f x :=
    nativeD5OriginalCechCoefficientFace_sections K T (Finset.subset_insert a s) V x
  have inverseRead (C D : (literalSixChartScheme K).Opens)
      (f' : op C ⟶ op D) (p' : op D ⟶ op C) (x : F.obj (op C)) :
      F.map p' (F.map f' x) = x := by
    have same : f' ≫ p' = 𝟙 (op C) := Subsingleton.elim _ _
    have comp : F.map f' ≫ F.map p' = 𝟙 (F.obj (op C)) := by
      rw [← F.map_comp, same, F.map_id]
    exact congrArg (fun q : F.obj (op C) ⟶ F.obj (op C) => q x) comp
  refine { toFun := L
           invFun := fun y => F.map p y
           left_inv := ?_
           right_inv := ?_
           map_add' := L.map_add
           map_smul' := L.map_smul }
  · intro x
    change F.map p (L x) = x
    rw [read]
    exact inverseRead A B f p x
  · intro x
    change L (F.map p x) = x
    rw [read]
    exact inverseRead B A p f x

theorem nativeD5OriginalCechAnchorFaceSectionEquiv_symm_apply (s : Finset (Fin 6))
    (y : chartSections V (nativeD5OriginalCechCoefficientSheaf K T (insert a s))) :
    (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s).symm y =
      T.val.presheaf.map (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h s).symm).op y :=
  rfl

#print axioms nativeD5OriginalCechAnchorFaceSectionEquiv
#print axioms nativeD5OriginalCechAnchorFaceSectionEquiv_symm_apply
end HigherReconstruction.D5ActualAffine
end
