import D5ActualOriginalCechAnchorCrossCochainRestrictions
import D5ActualOriginalCechAnchorCrossPair

/-! The unscaled inner inverse on the second off-anchor route
reads the indicated actual cochain coordinate. The two thin open
arrows from its original window to the deleted window agree. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_crossCochain_inverseRead
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∉ s.val) (b : Face s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    let ib := nativeD5OriginalCechInsertedOtherFace a s ha b
    let r := face s b
    let p := nativeD5OriginalCechAnchorInsertIndex a r (nativeD5OriginalCechAnchor_absent_face a s ha b)
    let ew := nativeD5OriginalCechWindow_anchor_erase_open K V a h s.val b.val ha b.property
    (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r.val).symm (c p) =
      T.val.presheaf.map (eqToHom ew.symm).op (c (face t ib)) := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let ib := nativeD5OriginalCechInsertedOtherFace a s ha b
  let r := face s b
  let p := nativeD5OriginalCechAnchorInsertIndex a r (nativeD5OriginalCechAnchor_absent_face a s ha b)
  let A := nativeD5OriginalCechWindow K V (t.val.erase b.val)
  let B := nativeD5OriginalCechWindow K V (insert a r.val)
  let C := nativeD5OriginalCechWindow K V r.val
  let e : A = B := congrArg (nativeD5OriginalCechWindow K V)
    (nativeActualCechAnchor_erase_other s.val a b.val ha b.property)
  let j : op A ⟶ op B := (eqToHom e.symm).op
  let v : op B ⟶ op C := (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h r.val).symm).op
  let q : op A ⟶ op C :=
    (eqToHom (nativeD5OriginalCechWindow_anchor_erase_open K V a h s.val b.val ha b.property).symm).op
  let F := T.val.presheaf
  let x : chartSections A T := c (face t ib)
  have slot : F.map j x = c p :=
    nativeD5OriginalCechSectionSlot_eqToHom K T V (n + 1) c (face t ib) p
      (nativeD5OriginalCechInsertedOtherFace_index a s ha b) e.symm
  have paths : j ≫ v = q := Subsingleton.elim _ _
  have maps : F.map j ≫ F.map v = F.map q := by rw [← F.map_comp, paths]
  calc
    _ = F.map v (c p) := nativeD5OriginalCechAnchorFaceSectionEquiv_symm_apply K T V a h r.val (c p)
    _ = F.map v (F.map j x) := congrArg (fun z : chartSections B T => F.map v z) slot.symm
    _ = _ := congrArg (fun f : F.obj (op A) ⟶ F.obj (op C) => f x) maps

#print axioms nativeD5OriginalCechAnchor_crossCochain_inverseRead
end HigherReconstruction.D5ActualAffine
end
