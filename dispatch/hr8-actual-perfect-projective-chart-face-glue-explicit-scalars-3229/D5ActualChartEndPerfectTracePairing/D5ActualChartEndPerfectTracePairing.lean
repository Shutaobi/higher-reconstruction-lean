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
  {I : Type v}

theorem nativeActualChartRetract_split_as_maps (P : NativeActualChartFreeRetract T U I)
    (V : X.Opens) (h : V ≤ U) :
    (P.projection V h).comp (P.inclusion V h) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact P.split V h x

variable [Fintype I] [DecidableEq I]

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
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  let i : chartSections V T →ₗ[A] (I → A) := P.inclusion V h
  let p : (I → A) →ₗ[A] chartSections V T := P.projection V h
  have sp : p.comp i = LinearMap.id := nativeActualChartRetract_split_as_maps P V h
  change actualEndTracePairingOfFreeRetract (R := A) (I := I) i p sp f g =
    Matrix.trace (actualFreeEndMatrixEquiv (R := A) (I := I) (actualEndSandwich i p (g * f)))
  rw [actualEndTracePairingOfFreeRetract_reads, actualEndSandwich_mul i p sp, map_mul]

theorem nativeActualEndPerfectTraceOnChart_independent
    {U' : X.Opens} {J : Type w} [Fintype J] [DecidableEq J]
    (P : NativeActualChartFreeRetract T U I) (Q : NativeActualChartFreeRetract T U' J)
    (W : X.Opens) (h : W ≤ U) (h' : W ≤ U') (f g : NativeActualEndOnOpen T W) :
    nativeActualEndPerfectTraceOnChart P W h f g =
      nativeActualEndPerfectTraceOnChart Q W h' f g := by
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  let i : chartSections W T →ₗ[A] (I → A) := P.inclusion W h
  let p : (I → A) →ₗ[A] chartSections W T := P.projection W h
  let i' : chartSections W T →ₗ[A] (J → A) := Q.inclusion W h'
  let p' : (J → A) →ₗ[A] chartSections W T := Q.projection W h'
  exact actualEndTracePairingOfFreeRetract_independent (R := A) i p
    (nativeActualChartRetract_split_as_maps P W h) i' p'
    (nativeActualChartRetract_split_as_maps Q W h') f g

#print axioms nativeActualChartRetract_split_as_maps
#print axioms nativeActualEndPerfectTraceOnChart
#print axioms nativeActualEndPerfectTraceOnChart_reads
#print axioms nativeActualEndPerfectTraceOnChart_independent
end HigherReconstruction.D5ActualAffine
end
