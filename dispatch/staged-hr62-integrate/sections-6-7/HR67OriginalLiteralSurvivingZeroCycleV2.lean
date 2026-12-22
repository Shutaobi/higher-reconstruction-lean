import HigherReconstruction.HR67OriginalSurvivingNoHProjection
import HigherReconstruction.HR67GZNativeHZeroEquiv
import HigherReconstruction.GJFunctor

/-! The final projection of the literal Ginzburg path on an arbitrary
original degree-zero coefficient array. Its cycle is the actual map
on cycles, and every avoiding-path value is the same literal array
extended by zero in the other degrees. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
    (E : CoefficientDifferential (k:=k) q) (e : I)

local notation "T" => (Differential.pc (CoefficientDifferential.differential E) e)
local notation "C" => (Differential.pathChart (CoefficientDifferential.differential E) e)
local notation "S" => (Ambient.dg (Surviving.deleted (PathChart.model C)))
local notation "F" => (Surviving.projection (PathChart.model C) (PC.unit T))

def originalNativeSurvivingZeroCycle (z : ZeroArray k q) : Coh.Z S :=
  (wholeMap (F).toMap.chain).cycles 0
    (originalPCNoHCycle T (nativeGZZeroCycle E z))

theorem originalNativeSurvivingZeroCycle_coeff (z : ZeroArray k q) (p : q.Miss e) :
    (originalNativeSurvivingZeroCycle E e z).val.val p = extendLinear 0 z p.val := by
  let x := nativeGZZeroCycle E z
  have hx : chart.values x.val = extendLinear 0 z :=
    (nativeGZZeroCycleRead_expand E x).symm.trans
      (congrArg (extendLinear 0) (nativeGZZeroCycle_read E z))
  calc
    _ = x.val ((C).model.b p.val) :=
      Surviving.originalPCNoHCycle_projection_coeff T (C).model x p
    _ = chart.values x.val p.val := (C).eval x.val p.val
    _ = _ := congrFun hx p.val

theorem originalNativeSurvivingZeroCycle_class (z : ZeroArray k q) :
    Coh.arrow F (Coh.classOf (T).adjoin (originalPCNoHCycle T (nativeGZZeroCycle E z))) =
      Coh.classOf S (originalNativeSurvivingZeroCycle E e z) := by
  let c := originalPCNoHCycle T (nativeGZZeroCycle E z)
  let g : Compatible (F).toMap.chain (whole (T).adjoin.gr) (whole (S).gr) :=
    wholeMap (F).toMap.chain
  change g.onH 0 (Submodule.Quotient.mk c) = Submodule.Quotient.mk (g.cycles 0 c)
  exact g.onH_mk 0 c

#print axioms originalNativeSurvivingZeroCycle_coeff
#print axioms originalNativeSurvivingZeroCycle_class
end HigherReconstruction.PCDual.GZ.Literal
end
