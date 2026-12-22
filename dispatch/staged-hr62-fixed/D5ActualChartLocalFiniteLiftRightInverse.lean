import D5ActualChartProjectedFrameVectorSections
import D5ActualChartLocalFiniteLiftLinear

/-! One family lifting the projected unit vectors on U splits
the given quotient on sections of every V≤U. No section lifts
are chosen on smaller opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v

variable {X : Scheme.{u}} {T M : X.Modules} {U : X.Opens}
variable {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualChartLocalFiniteLift_rightInverse
    (P : NativeActualChartFreeRetract T U I) (q : M ⟶ T) (w : I → chartSections U M)
    (lift : ∀ i, q.val.app (op U) (w i) = nativeActualChartProjectedFrameVector P U le_rfl i)
    (V : X.Opens) (hV : V ≤ U) (x : chartSections V T) :
    q.val.app (op V) (nativeActualChartLocalFiniteLift P w V hV x) = x := by
  let Q : chartSections V M →ₗ[chartRing V] chartSections V T := (q.val.app (op V)).hom
  have row (i : I) : Q (nativeActualSectionsRestriction U V hV M (w i)) =
      nativeActualChartProjectedFrameVector P V hV i := by
    calc
      _ = nativeActualSectionsRestriction U V hV T (q.val.app (op U) (w i)) :=
        PresheafOfModules.naturality_apply q.val (homOfLE hV).op (w i)
      _ = _ := (congrArg (fun y : chartSections U T => nativeActualSectionsRestriction U V hV T y)
        (lift i)).trans (nativeActualChartProjectedFrameVector_restrict P le_rfl hV i)
  change Q (nativeActualChartLocalFiniteLift P w V hV x) = x
  rw [nativeActualChartLocalFiniteLift_apply, map_sum]
  calc
    _ = ∑ i : I, P.inclusion V hV x i • Q (nativeActualSectionsRestriction U V hV M (w i)) :=
      Finset.sum_congr rfl (fun i _ => Q.map_smul _ _)
    _ = x := by
      simp only [row]
      exact nativeActualChartProjectedFrameVector_sum P V hV x

#print axioms nativeActualChartLocalFiniteLift_rightInverse
end HigherReconstruction.D5ActualAffine
end
