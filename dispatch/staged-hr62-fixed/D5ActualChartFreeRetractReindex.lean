import D5ActualChartFreeRetractLocalization

/-! Reindex the actual original local frame without replacing
its module, scalar, or open. Both inverse equations are retained
when the original frame had both. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v w

def actualFrameReindex (R : Type u) [CommRing R] {I : Type v} {J : Type w}
    (e : J ≃ I) : (I → R) ≃ₗ[R] (J → R) where
  toFun x := x ∘ e
  invFun y := y ∘ e.symm
  left_inv x := by
    funext i
    exact congrArg x (e.apply_symm_apply i)
  right_inv y := by
    funext j
    exact congrArg y (e.symm_apply_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X : Scheme.{u}} {T : X.Modules} {W : X.Opens} {I : Type v} {J : Type w}
variable (P : NativeActualChartFreeRetract T W I) (e : J ≃ I)

def nativeActualChartFreeRetractReindex : NativeActualChartFreeRetract T W J where
  inclusion V h := (actualFrameReindex (chartRing V) e).toLinearMap.comp (P.inclusion V h)
  projection V h := (P.projection V h).comp (actualFrameReindex (chartRing V) e).symm.toLinearMap
  split V h z := by
    change P.projection V h ((actualFrameReindex (chartRing V) e).symm
      (actualFrameReindex (chartRing V) e (P.inclusion V h z))) = z
    rw [LinearEquiv.symm_apply_apply]
    exact P.split V h z
  readInclusion hV hL z j := P.readInclusion hV hL z (e j)
  readProjection hV hL z := P.readProjection hV hL (z ∘ e.symm)

theorem nativeActualChartFreeRetractReindex_isFree
    (free : ∀ (V : X.Opens) (h : V ≤ W) (x : I → chartRing V),
      P.inclusion V h (P.projection V h x) = x)
    (V : X.Opens) (h : V ≤ W) (x : J → chartRing V) :
    let F := nativeActualChartFreeRetractReindex P e
    F.inclusion V h (F.projection V h x) = x := by
  let f := actualFrameReindex (chartRing V) e
  change f (P.inclusion V h (P.projection V h (f.symm x))) = x
  rw [free V h, f.apply_symm_apply]

#print axioms nativeActualChartFreeRetractReindex
#print axioms nativeActualChartFreeRetractReindex_isFree
end HigherReconstruction.D5ActualAffine
end
