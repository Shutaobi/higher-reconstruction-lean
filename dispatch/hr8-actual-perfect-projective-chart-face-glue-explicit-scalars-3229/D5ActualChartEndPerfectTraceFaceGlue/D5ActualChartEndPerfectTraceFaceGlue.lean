import D5ActualChartEndPerfectTracePairing
import D5ActualEndLocalizationPreservesMul

/-! True local End(T) perfect trace values commute with actual
face restrictions and agree on overlaps for compatible End
sections, even if the two charts used different free retracts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v w
variable {X : Scheme.{u}} {T : X.Modules} {U V W : X.Opens}
  {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualEndPerfectTraceOnChart_face
    (P : NativeActualChartFreeRetract T U I) (h : W ≤ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (ring : NativeActualRingLocalizes U W h S) (sections : NativeActualModuleLocalizes U W h T S)
    (F : NativeActualEndLocalization U W h T S)
    (f g : NativeActualEndOnOpen T U) :
    (X.presheaf.map (homOfLE h).op).hom (nativeActualEndPerfectTraceOnChart P U le_rfl f g) =
      nativeActualEndPerfectTraceOnChart P W h (F.map f) (F.map g) := by
  let r := (X.presheaf.map (homOfLE h).op).hom
  calc
    _ = r (Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P U le_rfl (g*f)))) :=
      congrArg r (nativeActualEndPerfectTraceOnChart_reads P U le_rfl f g)
    _ = Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P W h (F.map (g*f)))) :=
      nativeActualEndTraceOfRetract_reads_face P W h F (g*f)
    _ = Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P W h (F.map g * F.map f))) :=
      congrArg (fun a => Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P W h a)))
        (nativeActualEndLocalization_preserves_mul U W h T S ring sections F g f)
    _ = _ := (nativeActualEndPerfectTraceOnChart_reads P W h (F.map f) (F.map g)).symm

theorem nativeActualEndPerfectTraceOnChart_agrees_on_overlap
    {J : Type w} [Fintype J] [DecidableEq J]
    (P : NativeActualChartFreeRetract T U I) (Q : NativeActualChartFreeRetract T V J)
    (h : W ≤ U) (h' : W ≤ V)
    (S : Submonoid (X.presheaf.obj (op U))) (S' : Submonoid (X.presheaf.obj (op V)))
    (ring : NativeActualRingLocalizes U W h S) (sections : NativeActualModuleLocalizes U W h T S)
    (ring' : NativeActualRingLocalizes V W h' S') (sections' : NativeActualModuleLocalizes V W h' T S')
    (F : NativeActualEndLocalization U W h T S) (G : NativeActualEndLocalization V W h' T S')
    (f g : NativeActualEndOnOpen T U) (f' g' : NativeActualEndOnOpen T V)
    (read₁ : F.map f = G.map f') (read₂ : F.map g = G.map g') :
    (X.presheaf.map (homOfLE h).op).hom (nativeActualEndPerfectTraceOnChart P U le_rfl f g) =
      (X.presheaf.map (homOfLE h').op).hom (nativeActualEndPerfectTraceOnChart Q V le_rfl f' g') := by
  calc
    _ = nativeActualEndPerfectTraceOnChart P W h (F.map f) (F.map g) :=
      nativeActualEndPerfectTraceOnChart_face P h S ring sections F f g
    _ = nativeActualEndPerfectTraceOnChart Q W h' (F.map f) (F.map g) :=
      nativeActualEndPerfectTraceOnChart_independent P Q W h h' (F.map f) (F.map g)
    _ = nativeActualEndPerfectTraceOnChart Q W h' (G.map f') (G.map g') := by rw [read₁, read₂]
    _ = _ := (nativeActualEndPerfectTraceOnChart_face Q h' S' ring' sections' G f' g').symm

#print axioms nativeActualEndPerfectTraceOnChart_face
#print axioms nativeActualEndPerfectTraceOnChart_agrees_on_overlap
end HigherReconstruction.D5ActualAffine
end
