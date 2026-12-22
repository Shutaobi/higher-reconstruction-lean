import D5ActualEqualizerLocalization
import D5ActualSectionCoverExactRows
import D5ActualSectionCoverCutSquares
import D5ActualSectionProductOverLocalization

/-! Descent of locality for the very same original T. A finite cover
by true subordinate trivializing opens and their pair overlaps can
supply the coordinate-level localization data. The output is the
literal original Γ-restriction on the whole open, not an assigned
model or a positive Čech vanishing statement. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualSections_localized_of_finite_cover
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U)
    (cover : U ≤ ⨆ i, V i) (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U)))
    (onCover : ∀ i, NativeActualSectionFaceLocalizesAtOriginal U (V i) (nativeActualCutCover W V i)
      (hV i) (nativeActualCutCover_into W V i) T S)
    (onPair : ∀ p : I × I, NativeActualSectionFaceLocalizesAtOriginal U (nativeActualCoverPair V p)
      (nativeActualCoverPair (nativeActualCutCover W V) p) (inf_le_left.trans (hV p.1))
      (nativeActualCutCover_pair_into W V p) T S) :
    letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W hW T
    IsLocalizedModule S
      (show chartSections U T →ₗ[X.presheaf.obj (op U)] chartSections W T from nativeActualSectionsRestriction U W hW T) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let C := nativeActualCutCover W V
  let hC (i : I) : C i ≤ W := nativeActualCutCover_bounds W V i
  let hCU (i : I) : C i ≤ U := (hC i).trans hW
  letI : Module R (chartSections W T) := nativeActualSectionModule U W hW T
  letI (i : I) : Module R (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
  letI (i : I) : Module R (chartSections (C i) T) := nativeActualSectionModule U (C i) (hCU i) T
  letI (p : I × I) : Module R (chartSections (nativeActualCoverPair V p) T) :=
    nativeActualSectionModule U (nativeActualCoverPair V p) (inf_le_left.trans (hV p.1)) T
  letI (p : I × I) : Module R (chartSections (nativeActualCoverPair C p) T) :=
    nativeActualSectionModule U (nativeActualCoverPair C p) (inf_le_left.trans (hCU p.1)) T
  let upper := nativeActualSectionCoverTopEntry U V hV T
  let lower := nativeActualSectionCoverEntryOver U W hW C hC T
  let d := nativeActualSectionCoverDifference U V hV T
  let d' := nativeActualSectionCoverDifference U C hCU T
  let t : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W hW T
  let f := nativeActualCoverVertical U W hW V hV T
  let g := nativeActualCoverPairVertical U W hW V hV T
  have ex₀ := nativeActualSectionCover_top_exact U V hV cover T
  have ex₁ := nativeActualSectionCover_over_exact U W hW C hC (nativeActualCutCover_covers U W hW V cover) T
  have middle : IsLocalizedModule S f :=
    nativeActualSectionProductOver_localized U V C hV (nativeActualCutCover_into W V) T S onCover
  have right : IsLocalizedModule S g :=
    nativeActualSectionProductOver_localized U (nativeActualCoverPair V) (nativeActualCoverPair C)
      (fun p => inf_le_left.trans (hV p.1)) (nativeActualCutCover_pair_into W V) T S onPair
  change IsLocalizedModule S t
  exact actualEqualizer_isLocalizedModule_of_exact_rows S upper lower d d' t f g
    ex₀.2 ex₁.2 ex₀.1 ex₁.1 (nativeActualCoverVertical_entry U W hW V hV T)
    (nativeActualCoverPairVertical_difference U W hW V hV T) middle right

#print axioms nativeActualSections_localized_of_finite_cover
end HigherReconstruction.D5ActualAffine
end
