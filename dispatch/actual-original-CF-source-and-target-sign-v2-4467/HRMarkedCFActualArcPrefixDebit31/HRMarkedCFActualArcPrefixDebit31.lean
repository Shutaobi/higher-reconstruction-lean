import HigherReconstruction.HRMarkedCFActualArcTauEncoded31
import HigherReconstruction.HHAngularCFPrefix

/-! The live actual codimension-one parent spends the target and
source degrees at the literal endpoints. No original top-graph
slot is fabricated to obtain this degree comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}

def cfActualArcDebitAt31 (a : Arc b m) (r : Option I) (v : Vertex b m) : ℤ :=
  (if address a.2 < address v then axisDegree r else 0) +
    (if address (.inl a.1 : Vertex b m) < address v then 1-axisDegree r else 0)

private theorem sum_prefix_impulse31 (t v : Vertex b m) (q : ℤ) :
    (∑ w : Vertex b m, if address w < address v then if t=w then q else 0 else 0) =
      if address t < address v then q else 0 := by
  rw [Finset.sum_eq_single t]
  · simp only [if_true]
  · intro w _ h
    simp [Ne.symm h]
  · simp

theorem cfActualArcPrefixSpend31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (h : 0<s (a.1,r)) (v : Vertex b m) :
    prefixDegree (remaining s (a.1,r)) (cfActualArcBody31 a r d) v =
      prefixDegree s d v - cfActualArcDebitAt31 a r v := by
  simp only [prefixDegree,cfActualArcBody31,cfActualArcDuals_spend31 a r s h,cfActualArcDebitAt31]
  rw [← sum_prefix_impulse31 a.2 v (axisDegree r),
    ← sum_prefix_impulse31 (.inl a.1) v (1-axisDegree r),
    sub_add_eq_sub_sub,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v' _
  split <;> ring

omit [DecidableEq I] in
theorem cfActualArcBody_comm31 (a f : Arc b m) (r t : Option I) (d : Vertex b m → ℤ) :
    cfActualArcBody31 a r (cfActualArcBody31 f t d) =
      cfActualArcBody31 f t (cfActualArcBody31 a r d) := by
  funext v
  simp only [cfActualArcBody31]
  ring

#print axioms cfActualArcPrefixSpend31
#print axioms cfActualArcBody_comm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
