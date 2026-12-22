import D5ActualOriginalCechWindowAnchor
import D5ActualSpecOpenPresentation

/-! The original singleton window is literally the old affine chart,
with the original ring and original inclusion, rather than a second
chosen localization presentation of the same underlying open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechTopSingleton_open (a : Fin 6) :
    nativeD5OriginalCechWindow K ⊤ {a} = nativeD5OriginalSixOrderedAtlas K a := by
  simp [nativeD5OriginalCechWindow, nativeAtlasFiniteIntersection]

theorem nativeD5OriginalCechDegreeZeroWindow_oldChart (s : Intersection 6 0) :
    ∃ a : Fin 6, s.val = {a} ∧
      nativeD5OriginalCechWindow K ⊤ s.val = nativeD5OriginalSixOrderedAtlas K a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show s.val.card = 1 from s.property)
  exact ⟨a, ha, (congrArg (nativeD5OriginalCechWindow K ⊤) ha).trans
    (nativeD5OriginalCechTopSingleton_open K a)⟩

def nativeD5OriginalCechTopSingletonNamedSpec (a : Fin 6) :
    NativeActualSpecOpenPresentation (nativeD5OriginalCechWindow K ⊤ {a}) := by
  refine ⟨originalSixChartRing K (nativeD5SixChartIndex a),
    originalSixChartOpen K (nativeD5SixChartIndex a), nativeD5OriginalSixChartOpen K _, ?_⟩
  exact congrArg (fun W : (literalSixChartScheme K).Opens => W.carrier)
    (nativeD5OriginalCechTopSingleton_open K a).symm

theorem nativeD5OriginalCechTopSingletonNamedSpec_range (a : Fin 6) :
    let P := nativeD5OriginalCechTopSingletonNamedSpec K a
    letI : IsOpenImmersion P.incl := P.isOpen
    P.incl.opensRange = nativeD5OriginalCechWindow K ⊤ {a} := by
  let P := nativeD5OriginalCechTopSingletonNamedSpec K a
  letI : IsOpenImmersion P.incl := P.isOpen
  apply TopologicalSpace.Opens.ext
  exact P.range

#print axioms nativeD5OriginalCechTopSingleton_open
#print axioms nativeD5OriginalCechDegreeZeroWindow_oldChart
#print axioms nativeD5OriginalCechTopSingletonNamedSpec
#print axioms nativeD5OriginalCechTopSingletonNamedSpec_range
end HigherReconstruction.D5ActualAffine
end
