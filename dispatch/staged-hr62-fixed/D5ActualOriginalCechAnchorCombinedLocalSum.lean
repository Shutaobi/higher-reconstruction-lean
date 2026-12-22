import D5ActualOriginalCechAnchorCrossPair
import D5ActualOriginalCechAnchorDiagonalSummand

/-! A fixed genuine test open contained in one original chart.
For an output support omitting the anchor, add the actual diagonal
term to the paired off-anchor terms, all on sections of the same T.
This is a local displayed sum, not a sheaf complex, a global
contracting homotopy, or a positive vanishing statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)
variable (s : Finset (Fin 6)) (ha : a ∉ s)

abbrev NativeD5OriginalCechAnchorCrossInputs :=
  ∀ b : Face s, chartSections (nativeD5OriginalCechWindow K V ((insert a s).erase b.val)) T

def nativeD5OriginalCechAnchorCrossContribution
    (b : Face s) (x : chartSections (nativeD5OriginalCechWindow K V ((insert a s).erase b.val)) T) :
    chartSections (nativeD5OriginalCechWindow K V s) T :=
  let S := insert a s
  let eu := nativeD5OriginalCechWindow_anchor_erase_open K V a h s b.val ha b.property
  let es := nativeD5OriginalCechWindow_anchor_open K V a h s
  let F := T.val.presheaf
  let Out := chartSections (nativeD5OriginalCechWindow K V s) T
  let leftInput : chartSections (nativeD5OriginalCechWindow K V S) T :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val S)).val.app (op V) x
  let rightInput : chartSections (nativeD5OriginalCechWindow K V (s.erase b.val)) T :=
    F.map (eqToHom eu.symm).op x
  let left : Out := F.map (eqToHom es.symm).op (sign S b.val • leftInput)
  let right : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s)).val.app (op V)
    (sign (insert a (s.erase b.val)) a • rightInput)
  (sign S a • left : Out) + (sign s b.val • right : Out)

theorem nativeD5OriginalCechAnchorCross_sum_zero
    (xs : NativeD5OriginalCechAnchorCrossInputs K T V a s) :
    (∑ b : Face s, nativeD5OriginalCechAnchorCrossContribution K T V a h s ha b (xs b)) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  exact nativeD5OriginalCechWindow_anchor_crossPair K T V a h s b.val ha b.property (xs b)

def nativeD5OriginalCechAnchorDiagonalContribution
    (x : chartSections (nativeD5OriginalCechWindow K V s) T) :
    chartSections (nativeD5OriginalCechWindow K V s) T :=
  let S := insert a s
  let e := nativeD5OriginalCechWindow_anchor_open K V a h s
  let F := T.val.presheaf
  sign S a • (F.map (eqToHom e.symm).op
    (sign S a • F.map (nativeD5OriginalCechWindow_restriction K V (Finset.subset_insert a s)).op x))

theorem nativeD5OriginalCechAnchorCombinedLocalSum
    (x : chartSections (nativeD5OriginalCechWindow K V s) T)
    (xs : NativeD5OriginalCechAnchorCrossInputs K T V a s) :
    nativeD5OriginalCechAnchorDiagonalContribution K T V a h s x +
      (∑ b : Face s, nativeD5OriginalCechAnchorCrossContribution K T V a h s ha b (xs b)) = x := by
  rw [nativeD5OriginalCechAnchorCross_sum_zero K T V a h s ha xs, add_zero]
  exact (nativeD5OriginalCechWindow_anchor_diagonalSummand K T V a h s ha x).2

#print axioms nativeD5OriginalCechAnchorCrossContribution
#print axioms nativeD5OriginalCechAnchorCross_sum_zero
#print axioms nativeD5OriginalCechAnchorCombinedLocalSum
end HigherReconstruction.D5ActualAffine
end
