import D5ActualSectionCoverCutMaps

/-! The two genuine rows commute after cutting by W. Both routes
to any cover member or pair member are the same presheaf restriction
of the same given section. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}

theorem nativeActualCoverVertical_entry
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules)
    (x : chartSections U T) :
    nativeActualCoverVertical U W hW V hV T (nativeActualSectionCoverTopEntry U V hV T x) =
      nativeActualSectionCoverEntryOver U W hW (nativeActualCutCover W V) (nativeActualCutCover_bounds W V) T
        (nativeActualSectionsRestriction U W hW T x) := by
  funext i
  rw [nativeActualCoverVertical_apply, nativeActualSectionCoverTopEntry_apply, nativeActualSectionCoverEntryOver_apply]
  exact (nativeActualSectionsRestriction_comp_apply U (V i) (nativeActualCutCover W V i)
    (hV i) (nativeActualCutCover_into W V i) T x).symm.trans
    (nativeActualSectionsRestriction_comp_apply U W (nativeActualCutCover W V i)
      hW (nativeActualCutCover_bounds W V i) T x)

theorem nativeActualCoverPairVertical_difference
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules)
    (x : ∀ i, chartSections (V i) T) :
    nativeActualCoverPairVertical U W hW V hV T (nativeActualSectionCoverDifference U V hV T x) =
      nativeActualSectionCoverDifference U (nativeActualCutCover W V)
        (fun i => (nativeActualCutCover_bounds W V i).trans hW) T
        (nativeActualCoverVertical U W hW V hV T x) := by
  funext p
  rw [nativeActualCoverPairVertical_apply, nativeActualSectionCoverDifference_apply,
    nativeActualSectionCoverDifference_apply, nativeActualCoverVertical_apply, nativeActualCoverVertical_apply]
  let Z := nativeActualCoverPair V p
  let C := nativeActualCutCover W V
  let Y := nativeActualCoverPair C p
  let h : Y ≤ Z := nativeActualCutCover_pair_into W V p
  let R : CommRingCat.{u} := X.presheaf.obj (op Z)
  letI : Module R (chartSections Y T) := nativeActualSectionModule Z Y h T
  let r : chartSections Z T →ₗ[R] chartSections Y T := nativeActualSectionsRestriction Z Y h T
  change
    r (nativeActualSectionsRestriction (V p.1) Z inf_le_left T (x p.1) -
       nativeActualSectionsRestriction (V p.2) Z inf_le_right T (x p.2)) =
    nativeActualSectionsRestriction (C p.1) Y inf_le_left T
        (nativeActualSectionsRestriction (V p.1) (C p.1) (nativeActualCutCover_into W V p.1) T (x p.1)) -
      nativeActualSectionsRestriction (C p.2) Y inf_le_right T
        (nativeActualSectionsRestriction (V p.2) (C p.2) (nativeActualCutCover_into W V p.2) T (x p.2))
  rw [r.map_sub]
  have left :=
    (nativeActualSectionsRestriction_comp_apply (V p.1) Z Y inf_le_left h T (x p.1)).symm.trans
      (nativeActualSectionsRestriction_comp_apply (V p.1) (C p.1) Y
        (nativeActualCutCover_into W V p.1) inf_le_left T (x p.1))
  have right :=
    (nativeActualSectionsRestriction_comp_apply (V p.2) Z Y inf_le_right h T (x p.2)).symm.trans
      (nativeActualSectionsRestriction_comp_apply (V p.2) (C p.2) Y
        (nativeActualCutCover_into W V p.2) inf_le_right T (x p.2))
  exact congrArg₂ Sub.sub left right

#print axioms nativeActualCoverVertical_entry
#print axioms nativeActualCoverPairVertical_difference
end HigherReconstruction.D5ActualAffine
end
