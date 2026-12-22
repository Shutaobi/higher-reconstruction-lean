import D5ActualChartFreeRetractLocalization

/-! A real finite-free local retraction restricts to a genuine
subopen of the same chart and the same T; its equations are inherited. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

def NativeActualChartFreeRetract.onSubopen
    {X : Scheme.{u}} {T : X.Modules} {U V : X.Opens} {I : Type v}
    (P : NativeActualChartFreeRetract T U I) (h : V ≤ U) :
    NativeActualChartFreeRetract T V I where
  inclusion W hW := P.inclusion W (hW.trans h)
  projection W hW := P.projection W (hW.trans h)
  split W hW x := P.split W (hW.trans h) x
  readInclusion hQU hWQ x i := P.readInclusion (hQU.trans h) hWQ x i
  readProjection hQU hWQ x := P.readProjection (hQU.trans h) hWQ x

#print axioms NativeActualChartFreeRetract.onSubopen
end HigherReconstruction.D5ActualAffine
end
