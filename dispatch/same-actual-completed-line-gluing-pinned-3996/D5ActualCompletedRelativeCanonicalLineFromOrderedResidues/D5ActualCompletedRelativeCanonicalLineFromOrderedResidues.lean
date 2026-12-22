import D5ActualCompletedRelativeCanonicalLine
import D5ActualLinePairResidueRead

/-! The completed six-chart trivialization can consume precisely the
strictly ordered overlap scalar readings of the same canonical line.
For the original D5 determinant calculation this is where the actual
mixed first chart normalization and residual-pivot determinants belong.
No finite Tor dimension of the singular contraction is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualCompletedRelativeLineChartOpen (a : Fin 6) :
    IsOpenImmersion (nativeD5CompletedRelativeLineChart K c i hi a) :=
  originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)

abbrev nativeD5CompletedRelativeLineOpen (a : Fin 6) :
    (originalSixCompletedGlued K c i hi).Opens :=
  (nativeD5CompletedRelativeLineChart K c i hi a).opensRange

theorem nativeD5CompletedRelativeLine_trivial_of_actual_pair_scalar_reads
    (L : (originalSixCompletedGlued K c i hi).Modules)
    (coordinate : ∀ a : Fin 6, chartSections (nativeD5CompletedRelativeLineOpen K c i hi a) L
      ≃ₗ[chartRing (nativeD5CompletedRelativeLineOpen K c i hi a)] chartRing (nativeD5CompletedRelativeLineOpen K c i hi a))
    (reads : ∀ a b : Fin 6, a < b →
      NativeActualLineScalarPairRead (nativeD5CompletedRelativeLineOpen K c i hi) L
        (fun a => (coordinate a).symm (1 : chartRing (nativeD5CompletedRelativeLineOpen K c i hi a))) a b)
    (localizes : ∀ b : Σ a : Fin 6, nativeD5CompletedRelativeLineChartRing K c i hi a,
      NativeActualModuleLocalizes (nativeD5CompletedRelativeLineOpen K c i hi b.1)
        (nativeActualAtlasBasicOpen (nativeD5CompletedRelativeLineChart K c i hi) b)
        (nativeActualChartBasicOpen_le (nativeD5CompletedRelativeLineChart K c i hi b.1) b.2) L
        (nativeActualAtlasBasicPowers (nativeD5CompletedRelativeLineChart K c i hi) b)) :
    ∃ e : nativeStructureModule (originalSixCompletedGlued K c i hi) ≅ L, ∀ a : Fin 6,
      e.hom.val.app (op (nativeD5CompletedRelativeLineOpen K c i hi a))
        (1 : chartRing (nativeD5CompletedRelativeLineOpen K c i hi a)) =
      (coordinate a).symm (1 : chartRing (nativeD5CompletedRelativeLineOpen K c i hi a)) := by
  let F : NativeActualRankOneChartFrames (nativeD5CompletedRelativeLineChart K c i hi) L :=
    { coordinate := coordinate
      agrees := nativeActualLineGenerators_compatible_of_scalarPairs
        (nativeD5CompletedRelativeLineOpen K c i hi) L _ reads
      localizes := localizes }
  exact nativeD5CompletedRelativeLine_trivial_on_actual_folded_atlas K c i hi L F

#print axioms nativeD5CompletedRelativeLine_trivial_of_actual_pair_scalar_reads
end HigherReconstruction.D5ActualAffine
end
