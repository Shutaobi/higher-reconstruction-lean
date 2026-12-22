import D5ActualChartFreeRetractLocalization

/-! The finite retraction's literal projected unit vectors, and
their exact restriction and linear combination on every subopen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v

variable {X : Scheme.{u}} {T M : X.Modules}
variable {U V W : X.Opens} {I : Type v} [DecidableEq I]

def nativeActualChartProjectedFrameVector
    (P : NativeActualChartFreeRetract T U I) (V : X.Opens) (hV : V ≤ U) (i : I) :
    chartSections V T :=
  P.projection V hV (Pi.single i (1 : chartRing V))

theorem nativeActualChartProjectedFrameVector_restrict
    (P : NativeActualChartFreeRetract T U I) (hV : V ≤ U) (hW : W ≤ V) (i : I) :
    nativeActualSectionsRestriction V W hW T (nativeActualChartProjectedFrameVector P V hV i) =
      nativeActualChartProjectedFrameVector P W (hW.trans hV) i := by
  unfold nativeActualChartProjectedFrameVector
  apply (P.readProjection hV hW (Pi.single i (1 : chartRing V))).trans
  apply congrArg (fun x : I → chartRing W => P.projection W (hW.trans hV) x)
  funext k
  by_cases hk : k = i
  · subst k
    simp
  · simp [Pi.single_apply, hk, Ne.symm hk]

theorem nativeActualChartProjectedFrameVector_sum [Fintype I]
    (P : NativeActualChartFreeRetract T U I) (V : X.Opens) (hV : V ≤ U) (x : chartSections V T) :
    (∑ i : I, P.inclusion V hV x i • nativeActualChartProjectedFrameVector P V hV i) = x := by
  let c := P.inclusion V hV x
  let p := P.projection V hV
  let unit (i : I) : I → chartRing V := Pi.single i 1
  have hs : (∑ i : I, c i • unit i) = c := by
    funext k
    simp [unit, Pi.single_apply, mul_ite]
  calc
    _ = p (∑ i : I, c i • unit i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => (p.map_smul (c i) (unit i)).symm)
    _ = p c := congrArg p hs
    _ = x := P.split V hV x

theorem nativeActualChartProjectedFrameVector_lifts
    (P : NativeActualChartFreeRetract T U I) (q : M ⟶ T)
    (h : Function.Surjective (fun y : chartSections U M => q.val.app (op U) y)) :
    ∃ w : I → chartSections U M,
      ∀ i, q.val.app (op U) (w i) = nativeActualChartProjectedFrameVector P U le_rfl i := by
  classical
  exact ⟨fun i => Classical.choose (h (nativeActualChartProjectedFrameVector P U le_rfl i)),
    fun i => Classical.choose_spec (h (nativeActualChartProjectedFrameVector P U le_rfl i))⟩

#print axioms nativeActualChartProjectedFrameVector_restrict
#print axioms nativeActualChartProjectedFrameVector_sum
#print axioms nativeActualChartProjectedFrameVector_lifts
end HigherReconstruction.D5ActualAffine
end
