import D5ActualOriginalCechAnchorCrossCochainInverseRead

/-! A single off-anchor pair of the actual cochain cancels. This
uses the actual anchor inverse and the actual H at the deleted
support, paired by the pre-existing signed cross identity. It
does not yet sum over the other faces. -/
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

theorem nativeD5OriginalCechAnchor_crossCochain_pairCancel
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∉ s.val) (b : Face s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    let ib := nativeD5OriginalCechInsertedOtherFace a s ha b
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
    (sign t.val a • (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val).symm
        (sign t.val b.val •
          (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app
            (op V) (c (face t ib))) : Out) +
      (sign s.val b.val •
        (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app
          (op V) (nativeD5OriginalCechAnchorH_positive K T V a h n c (face s b)) : Out) =
      (0 : Out) := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let ib := nativeD5OriginalCechInsertedOtherFace a s ha b
  let r := face s b
  let W := nativeD5OriginalCechWindow K V s.val
  let E := nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val
  let F := T.val.presheaf
  let q := (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h s.val).symm).op
  let w := (eqToHom (nativeD5OriginalCechWindow_anchor_erase_open K V a h s.val b.val ha b.property).symm).op
  let α := sign t.val a
  let β := sign t.val b.val
  let γ := sign s.val b.val
  let δ := sign (insert a r.val) a
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let In := chartSections V (nativeD5OriginalCechCoefficientSheaf K T r.val)
  let x : chartSections (nativeD5OriginalCechWindow K V (t.val.erase b.val)) T := c (face t ib)
  let y : chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val) :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app (op V) x
  let z : In := F.map w x
  let f : In → Out := fun j =>
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app (op V) j
  have left : E.symm (β • y) = (F.map q (β • y) : chartSections W T) :=
    nativeD5OriginalCechAnchorFaceSectionEquiv_symm_apply K T V a h s.val (β • y)
  have right : nativeD5OriginalCechAnchorH_positive K T V a h n c r = (δ • z : In) :=
    (nativeD5OriginalCechAnchorH_positive_apply_absent K T V a h n c r
      (nativeD5OriginalCechAnchor_absent_face a s ha b)).trans
        (congrArg (fun j : In => δ • j)
          (nativeD5OriginalCechAnchor_crossCochain_inverseRead K T V a h s ha b c))
  calc
    _ = (α • F.map q (β • y) : Out) + (γ • f (δ • z) : Out) :=
      congrArg₂ (fun l k : Out => (α • l : Out) + (γ • k : Out)) left (congrArg f right)
    _ = _ := nativeD5OriginalCechWindow_anchor_crossPair K T V a h s.val b.val ha b.property x

#print axioms nativeD5OriginalCechAnchor_crossCochain_pairCancel
end HigherReconstruction.D5ActualAffine
end
