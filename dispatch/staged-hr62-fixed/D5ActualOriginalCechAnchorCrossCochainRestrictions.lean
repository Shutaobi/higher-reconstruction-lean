import D5ActualOriginalCechAnchorCrossRestrictionPaths
import D5ActualOriginalCechAnchorEraseInsertIndex

/-! The off-anchor restriction paths evaluate one and the same
coordinate of the actual original T cochain, not two separately
chosen sections. This establishes the unsigned reads only. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechSectionSlot_eqToHom
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V n) (s t : Intersection 6 n)
    (eqIndex : s = t)
    (eqOpen : nativeD5OriginalCechWindow K V t.val = nativeD5OriginalCechWindow K V s.val) :
    T.val.presheaf.map (eqToHom eqOpen).op (c s) =
      (c t : chartSections (nativeD5OriginalCechWindow K V t.val) T) := by
  subst t
  let A := nativeD5OriginalCechWindow K V s.val
  let F := T.val.presheaf
  have same : (eqToHom eqOpen).op = 𝟙 (op A) := Subsingleton.elim _ _
  have maps : F.map (eqToHom eqOpen).op = 𝟙 (F.obj (op A)) := by
    rw [same, F.map_id]
  exact congrArg (fun f : F.obj (op A) ⟶ F.obj (op A) => f (c s)) maps

variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_crossCochainRestrictions
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∉ s.val) (b : Face s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    let ib := nativeD5OriginalCechInsertedOtherFace a s ha b
    let r := face s b
    let p := nativeD5OriginalCechAnchorInsertIndex a r (nativeD5OriginalCechAnchor_absent_face a s ha b)
    (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val).symm
        ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app (op V)
          (c (face t ib))) =
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app (op V)
        ((nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r.val).symm (c p)) := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let ib := nativeD5OriginalCechInsertedOtherFace a s ha b
  let r := face s b
  let p := nativeD5OriginalCechAnchorInsertIndex a r (nativeD5OriginalCechAnchor_absent_face a s ha b)
  let e := congrArg (nativeD5OriginalCechWindow K V)
    (nativeActualCechAnchor_erase_other s.val a b.val ha b.property)
  let x : chartSections (nativeD5OriginalCechWindow K V ((insert a s.val).erase b.val)) T := c (face t ib)
  let P := nativeD5OriginalCechWindow K V (insert a r.val)
  let y : chartSections P T := T.val.presheaf.map (eqToHom e.symm).op x
  have read : y = c p :=
    nativeD5OriginalCechSectionSlot_eqToHom K T V (n + 1) c (face t ib) p
      (nativeD5OriginalCechInsertedOtherFace_index a s ha b) e.symm
  exact (nativeD5OriginalCechAnchor_crossRestrictionPaths K T V a h s.val b ha x).trans
    (congrArg (fun z : chartSections P T =>
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app (op V)
        ((nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r.val).symm z)) read)

#print axioms nativeD5OriginalCechSectionSlot_eqToHom
#print axioms nativeD5OriginalCechAnchor_crossCochainRestrictions
end HigherReconstruction.D5ActualAffine
end
