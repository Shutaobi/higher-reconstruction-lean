import D5ActualOriginalCechTopWindowAddEquiv
import D5ActualOriginalCechCoefficientSheaf
import D5ActualSectionsRestrictionOver

/-! The top-window read is scalar compatible with the actual module
action on the original meet coefficient and the true O(⊤)→O(W_s). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechTopWindowAddEquiv_topScalar
    (E : (literalSixChartScheme K).Modules) (s : Finset (Fin 6))
    (a : chartRing (⊤ : (literalSixChartScheme K).Opens))
    (x : chartSections (⊤ : (literalSixChartScheme K).Opens) (nativeD5OriginalCechCoefficientSheaf K E s)) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    nativeD5OriginalCechTopWindowAddEquiv K E s (a • x) =
      (nativeActualOpenRingRestriction ⊤ W le_top a) • nativeD5OriginalCechTopWindowAddEquiv K E s x := by
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let V := nativeD5OriginalCechWindow K ⊤ s
  let Z : (literalSixChartScheme K).Opens := ⊤
  let h : W ≤ V := leOfHom (nativeD5OriginalCechTopWindowIncl K s)
  let q : op V ⟶ op W := (nativeD5OriginalCechTopWindowIncl K s).op
  let xV : chartSections V E := x
  let b : chartRing V := nativeActualOpenRingRestriction Z V le_top a
  have read : nativeActualOpenRingRestriction V W h b = nativeActualOpenRingRestriction Z W le_top a := by
    exact (nativeActualOpenRingRestriction_comp_apply Z V W le_top h a).symm
  change E.val.map q (b • xV) =
    (nativeActualOpenRingRestriction Z W le_top a) • E.val.map q xV
  calc
    _ = (nativeActualOpenRingRestriction V W h b) • E.val.map q xV := E.val.map_smul q b xV
    _ = _ := congrArg (fun r : chartRing W => r • E.val.map q xV) read

#print axioms nativeD5OriginalCechTopWindowAddEquiv_topScalar
end HigherReconstruction.D5ActualAffine
end
