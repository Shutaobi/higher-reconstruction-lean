import D5ActualOriginalSixSpecChartScalars
import D5ActualOriginalFirstOrderedAtlas
import D5ActualOpenSpecScalarFlat
import HROriginalKMSecondCartanBase

/-! Each actual original chart's structure sections are flat over
the exact Cartan ring. The two kinds of affine chart use the already
checked Cartan coordinate readbacks and the same scheme morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open UniversalSixth UniversalResidual
open HROriginalSecondSixthGlue HROriginalSecondToFirst HROriginalKMSixChartSurfaceRingDiagram HROriginalFirstWire
open HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem nativeD5OriginalSixChart_compCartan (a : Option (Fin 5)) :
    literalSixChartIncl K a ≫ nativeD5SixToActualCartan K =
      chartToFirst K a ≫ firstWireToCartan K := by
  calc
    _ = (literalSixChartIncl K a ≫ literalSixChartToFirst K) ≫ firstWireToCartan K := by
      simp only [nativeD5SixToActualCartan, firstWireToCartan, exactSpecMap, Category.assoc]
    _ = _ := congrArg (fun j : chart K a ⟶ firstWire K => j ≫ firstWireToCartan K)
      (literalSixChartIncl_reads K a)

theorem nativeD5OriginalSixChartGamma_flat (a : Option (Fin 5)) :
    letI := nativeD5OriginalSixChartOpen K a
    let W := (originalSixChartOpen K a).opensRange
    letI : Algebra (OriginalParameters K) ((literalSixChartScheme K).presheaf.obj (op W)) :=
      (nativeActualOpenBaseScalar
        (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) W).toAlgebra
    Module.Flat (OriginalParameters K) ((literalSixChartScheme K).presheaf.obj (op W)) := by
  cases a with
  | none =>
    letI := nativeD5OriginalSixChartOpen K none
    exact nativeActualOpenSpecSections_flat_ofExactScalar (nativeD5SixToActualCartan K)
      (originalSixChartOpen K none) (CommRingCat.ofHom (oldUPuBScalar K))
      ((nativeD5OriginalSixChart_compCartan K none).trans (originalSixthChart_reads_same_Cartan K))
      (oldUPrincipal_flat_actualB K)
  | some r =>
    letI := nativeD5OriginalSixChartOpen K (some r)
    exact nativeActualOpenSpecSections_flat_ofExactScalar (nativeD5SixToActualCartan K)
      (originalSixChartOpen K (some r)) (CommRingCat.ofHom (originalResidualBScalar K r))
      ((nativeD5OriginalSixChart_compCartan K (some r)).trans (originalVChart_reads_same_Cartan K r))
      (actualUniversalResidualChart_flat_originalBase K r)

theorem nativeD5OriginalSixGammaSingleton_flat (a : Fin 6) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) {a}
    letI : Algebra (OriginalParameters K) ((literalSixChartScheme K).presheaf.obj (op W)) :=
      (nativeActualOpenBaseScalar
        (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) W).toAlgebra
    Module.Flat (OriginalParameters K) ((literalSixChartScheme K).presheaf.obj (op W)) := by
  let j := originalSixChartOpen K (nativeD5SixChartIndex a)
  letI := nativeD5OriginalSixChartOpen K (nativeD5SixChartIndex a)
  let FlatOn (W : (literalSixChartScheme K).Opens) : Prop :=
    letI : Algebra (OriginalParameters K) ((literalSixChartScheme K).presheaf.obj (op W)) :=
      (nativeActualOpenBaseScalar
        (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) W).toAlgebra
    Module.Flat (OriginalParameters K) ((literalSixChartScheme K).presheaf.obj (op W))
  have h : nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) {a} = j.opensRange := by
    change ({a} : Finset (Fin 6)).inf (nativeD5OriginalSixOrderedAtlas K) = j.opensRange
    exact Finset.inf_singleton
  change FlatOn (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) {a})
  exact Eq.mpr (congrArg FlatOn h) (nativeD5OriginalSixChartGamma_flat K (nativeD5SixChartIndex a))

#print axioms nativeD5OriginalSixChartGamma_flat
#print axioms nativeD5OriginalSixGammaSingleton_flat
end HigherReconstruction.D5ActualAffine
end
