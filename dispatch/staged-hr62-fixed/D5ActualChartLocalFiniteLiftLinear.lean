import D5ActualChartFreeRetractLocalization

/-! Once sections are chosen on one actual frame open U, use
their restrictions, not new choices on smaller opens, for the
finite linear lift. This does not assume that the lift is global. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v

variable {X : Scheme.{u}} {T M : X.Modules} {U : X.Opens}
variable {I : Type v} [Fintype I]

def nativeActualChartLocalFiniteLift
    (P : NativeActualChartFreeRetract T U I) (w : I → chartSections U M)
    (V : X.Opens) (hV : V ≤ U) : chartSections V T →ₗ[chartRing V] chartSections V M := by
  let p := P.inclusion V hV
  let v (i : I) : chartSections V M := nativeActualSectionsRestriction U V hV M (w i)
  refine { toFun := fun x => ∑ i : I, p x i • v i, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · intro r x
    change (∑ i : I, p (r • x) i • v i) = r • ∑ i : I, p x i • v i
    rw [map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change (r * p x i) • v i = r • (p x i • v i)
    exact mul_smul r (p x i) (v i)

theorem nativeActualChartLocalFiniteLift_apply
    (P : NativeActualChartFreeRetract T U I) (w : I → chartSections U M)
    (V : X.Opens) (hV : V ≤ U) (x : chartSections V T) :
    nativeActualChartLocalFiniteLift P w V hV x =
      ∑ i : I, P.inclusion V hV x i • nativeActualSectionsRestriction U V hV M (w i) :=
  rfl

#print axioms nativeActualChartLocalFiniteLift
#print axioms nativeActualChartLocalFiniteLift_apply
end HigherReconstruction.D5ActualAffine
end
