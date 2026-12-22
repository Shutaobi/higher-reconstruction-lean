import D5ActualProjectiveEndTraceIndependence
import D5ActualProjectiveEndTraceOnChartFace

/-! Perfect local duality of the same original End(T) on an
actual locally finite free retreat, independently of the
chosen retract of that actual section module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v w
variable {X : Scheme.{u}} {T : X.Modules} {U : X.Opens}
  {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualChartRetract_split_as_maps (P : NativeActualChartFreeRetract T U I)
    (V : X.Opens) (h : V ≤ U) :
    (P.projection V h).comp (P.inclusion V h) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact P.split V h x

def nativeActualEndPerfectTraceOnChart (P : NativeActualChartFreeRetract T U I)
    (V : X.Opens) (h : V ≤ U) :
    NativeActualEndOnOpen T V ≃ₗ[X.presheaf.obj (op V)]
      Module.Dual (X.presheaf.obj (op V)) (NativeActualEndOnOpen T V) :=
  actualEndTracePairingOfFreeRetract (P.inclusion V h) (P.projection V h)
    (nativeActualChartRetract_split_as_maps P V h)

theorem nativeActualEndPerfectTraceOnChart_reads
    (P : NativeActualChartFreeRetract T U I) (V : X.Opens) (h : V ≤ U)
    (f g : NativeActualEndOnOpen T V) :
    nativeActualEndPerfectTraceOnChart P V h f g =
      Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P V h (g * f))) := by
  change actualEndTracePairingOfFreeRetract (P.inclusion V h) (P.projection V h)
    (nativeActualChartRetract_split_as_maps P V h) f g = _
  rw [actualEndTracePairingOfFreeRetract_reads]
  change _ = Matrix.trace (actualFreeEndMatrixEquiv
    (actualEndSandwich (P.inclusion V h) (P.projection V h) (g * f)))
  rw [actualEndSandwich_mul _ _ (nativeActualChartRetract_split_as_maps P V h), map_mul]

theorem nativeActualEndPerfectTraceOnChart_independent
    {U' : X.Opens} {J : Type w} [Fintype J] [DecidableEq J]
    (P : NativeActualChartFreeRetract T U I) (Q : NativeActualChartFreeRetract T U' J)
    (W : X.Opens) (h : W ≤ U) (h' : W ≤ U') (f g : NativeActualEndOnOpen T W) :
    nativeActualEndPerfectTraceOnChart P W h f g =
      nativeActualEndPerfectTraceOnChart Q W h' f g :=
  actualEndTracePairingOfFreeRetract_independent
    (P.inclusion W h) (P.projection W h) (nativeActualChartRetract_split_as_maps P W h)
    (Q.inclusion W h') (Q.projection W h') (nativeActualChartRetract_split_as_maps Q W h')
    f g

#print axioms nativeActualChartRetract_split_as_maps
#print axioms nativeActualEndPerfectTraceOnChart
#print axioms nativeActualEndPerfectTraceOnChart_reads
#print axioms nativeActualEndPerfectTraceOnChart_independent
end HigherReconstruction.D5ActualAffine
end
