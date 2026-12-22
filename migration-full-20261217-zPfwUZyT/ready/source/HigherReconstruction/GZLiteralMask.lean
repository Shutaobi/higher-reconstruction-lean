import HigherReconstruction.GZLiteralZero
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def mask (n : ℤ) (f : q.Path → k) (p : q.Path) : k :=
  if degree I J q p = n then f p else 0

theorem mask_grade (n : ℤ) (f : q.Path → k) : homogeneous n (mask n f) :=
  fun _ h => if_neg h

theorem mask_value (f : q.Path → k) {n : ℤ} {v : Test k I J q}
    (hv : v ∈ inDegree k I J q n) :
    (Finsupp.linearCombination k (mask n f)) v = (Finsupp.linearCombination k f) v := by
  have ht := (Finsupp.mem_supported ..).mp hv
  rw [← Finsupp.sum_single v,Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hn : degree I J q p = n := ht hp
  rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,mask,if_pos hn]

theorem d_depends (E : CoefficientDifferential (k:=k) q) (f : q.Path → k) (p : q.Path) :
    E.d (mask (degree I J q p-1) f) p = E.d f p := by
  let v := toTest E.d E.continuous (test k I J q p)
  have hv := toTest_grade E.d E.continuous E.grade (test_grade k I J q p)
  have H (g : q.Path → k) : (Finsupp.linearCombination k g) v = E.d g p := by
    dsimp only [v]
    rw [toTest,test,Finsupp.linearCombination_single,one_smul,row_eval]
    change E.d (coordinate (Finsupp.linearCombination k g)) p = _
    rw [coordinate_lc]
  rw [← H,← H]
  exact mask_value f hv

theorem restrict_d (E : CoefficientDifferential (k:=k) q) (f : q.Path → k) :
    restrictZero (E.d (mask (-1) f)) = restrictZero (E.d f) := by
  funext p
  have h := d_depends E f p.val
  have h0 : degree I J q p.val-1 = -1 := by unfold degree; rw [p.property]; norm_num
  rwa [h0] at h

#print axioms d_depends
#print axioms restrict_d
end HigherReconstruction.PCDual.GZ.Literal

