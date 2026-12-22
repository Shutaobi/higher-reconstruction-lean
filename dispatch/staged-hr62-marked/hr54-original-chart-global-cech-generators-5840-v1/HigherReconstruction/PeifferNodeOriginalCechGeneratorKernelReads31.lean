import HigherReconstruction.PeifferNodeOriginalCechGeneratorAtoms31
import HigherReconstruction.PeifferNodeActualCompletedChartKernels31

/-! Read the original scalar and line generators under the already
checked exact actual completed chart kernel equivalences. Both line
generators use the very same chosen kernel equivalence. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private theorem nodeScalarOneEval31 {D R : Type*} [CommRing D] [CommRing R]
    (p : D →+* R) (a : R) : a • p.toSemilinearMap (1 : D) = a := by
  change a * p (1 : D) = a
  rw [map_one, mul_one]

private theorem nodeReflectionAntiScaledCongr31 {k S : Type u} {X : Type*}
    [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)
    (g : r.anti → X) (a : r.base) {x y : r.anti} (h : x = y) :
    g (a • x) = g (a • y) := congrArg (fun z : r.anti => g (a • z)) h

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- The choice comes from the actual scalar kernel of the two
original completed chart restrictions. -/
def literalCompletedNodeActualFixedReadEquiv31 :=
  Classical.choose (literalCompletedNodeActualChartKernel0Flat31 k)

/-- Use a single choice from the exact original anti-fixed kernel. -/
def literalCompletedNodeActualLineReadEquiv31 :=
  Classical.choose (literalCompletedNodeActualChartKernel1Flat31 k)

def literalCompletedNodeActualScalarRestrictionRead31 (a : Formal k) :=
  let e := literalCompletedNodeActualFixedReadEquiv31 k
  let h := Classical.choose_spec (literalCompletedNodeActualChartKernel0Flat31 k) a (1 : cone k)
  (congrArg (fun x => (e x).val) (nodeScalarOneEval31 (baseEval (reflection k) (formalS k)).toRingHom a).symm).trans
    (h.trans (literalCompletedNodeGlueOneChartAtom31 k a))

def literalCompletedNodeActualARestRead31 (a : Formal k) :=
  let e := literalCompletedNodeActualLineReadEquiv31 k
  let h := Classical.choose_spec (literalCompletedNodeActualChartKernel1Flat31 k) a (lineA k)
  (nodeReflectionAntiScaledCongr31 (reflection k) (fun x => (e x).val) a
      (evalA (reflection k) (formalS k)).symm).trans
    (h.trans (literalCompletedNodeGlueAChartAtom31 k a))

def literalCompletedNodeActualBRestRead31 (a : Formal k) :=
  let e := literalCompletedNodeActualLineReadEquiv31 k
  let h := Classical.choose_spec (literalCompletedNodeActualChartKernel1Flat31 k) a (lineB k)
  (nodeReflectionAntiScaledCongr31 (reflection k) (fun x => (e x).val) a
      (evalB (reflection k) (formalS k)).symm).trans
    (h.trans (literalCompletedNodeGlueBChartAtom31 k a))

#print axioms literalCompletedNodeActualScalarRestrictionRead31
#print axioms literalCompletedNodeActualARestRead31
#print axioms literalCompletedNodeActualBRestRead31
end HigherReconstruction.ResidueDual.Node.Cech
end
