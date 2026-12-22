
import HigherReconstruction.GZSandwichApplication
import HigherReconstruction.GZSandwichGrade
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
universe u
variable {k I J L : Type u} [Field k] {q : GradedQuiver I J}

abbrev PathDegree (q : GradedQuiver I J) (n : ℤ) := {p : q.Path // degree I J q p = n}

theorem pair_supported {S : Type u} {P : S → Prop} {r : S →₀ k}
    (h : ∀ i ∈ r.support, P i) (x : S → k) :
    RowFinite.pair (fun i : Subtype P => x i.val) (r.subtypeDomain P) = RowFinite.pair x r := by
  simp only [RowFinite.pair,Finsupp.lsum_apply]
  exact Finsupp.sum_subtypeDomain_index (h := fun i a => x i * a) h

def differentialRows (E : CoefficientDifferential (k:=k) q) (p : q.Path) :=
  toTest E.d E.continuous (test k I J q p)

theorem differential_apply (E : CoefficientDifferential (k:=k) q) (x : q.Path → k) :
    RowFinite.act (differentialRows E) x = E.d x := by
  funext p
  change RowFinite.pair x (toTest E.d E.continuous (test k I J q p)) = E.d x p
  rw [pair_lc,toTest,test,Finsupp.linearCombination_single,one_smul,row_eval]
  change E.d (coordinate (Finsupp.linearCombination k x)) p = _
  rw [coordinate_lc]

def differentialDegreeRows (E : CoefficientDifferential (k:=k) q) (n : ℤ) (p : PathDegree q (n+1)) :
    PathDegree q n →₀ k :=
  (differentialRows E p.val).subtypeDomain (fun z => degree I J q z = n)

theorem differential_degree_apply (E : CoefficientDifferential (k:=k) q) (n : ℤ)
    (x : q.Path → k) (p : PathDegree q (n+1)) :
    RowFinite.act (differentialDegreeRows E n) (fun z => x z.val) p = E.d x p.val := by
  have hrow := toTest_grade E.d E.continuous E.grade (test_grade k I J q p.val)
  have hs := (Finsupp.mem_supported ..).mp hrow
  have h (z : q.Path) (hz : z ∈ (differentialRows E p.val).support) : degree I J q z = n := by
    have e := hs hz
    change degree I J q z = degree I J q p.val - 1 at e
    rw [p.property] at e
    omega
  exact (pair_supported h x).trans (congrFun (differential_apply E x) p.val)

variable [Fintype L]

def sandwichDegreeRows (r : L → ℤ) (rel : L → q.Path → k) (n : ℤ) (p : PathDegree q n) :
    {c : Sandwich q L // sandwichDegree r c = n} →₀ k :=
  (sandwichRows rel p.val).subtypeDomain (fun c => sandwichDegree r c = n)

theorem sandwich_degree_apply (r : L → ℤ) (rel : L → q.Path → k)
    (g : ∀ i, homogeneous (r i) (rel i)) (n : ℤ) (p : PathDegree q n) (x : Sandwich q L → k) :
    RowFinite.act (sandwichDegreeRows r rel n) (fun z => x z.val) p =
      RowFinite.act (sandwichRows rel) x p.val := by
  apply pair_supported
  intro c hc
  by_contra he
  apply Finsupp.mem_support_iff.mp hc
  exact sandwich_row_degree r rel g p.val c (fun e => he (e.symm.trans p.property))

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

omit [Fintype L] in
theorem differential_degree_closed (E : CoefficientDifferential (k:=k) q) (n : ℤ) :
    IsClosed (Set.range (RowFinite.act (differentialDegreeRows E n))) :=
  RowFinite.range_closed _

omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
theorem sandwich_degree_finite (r : L → ℤ) (rel : L → q.Path → k) (n : ℤ)
    (f : {c : Sandwich q L // sandwichDegree r c = n} →₀ k) :
    RowFinite.act (sandwichDegreeRows r rel n) f =
      ∑ c ∈ f.support, f c • (fun p : PathDegree q n => actualSandwich rel c.val p.val) := by
  funext p
  rw [act_finite_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  change f c * sandwichRows rel p.val c.val = f c * actualSandwich rel c.val p.val
  rw [column_sandwich]

theorem sandwich_degree_closure (r : L → ℤ) (rel : L → q.Path → k) (n : ℤ) :
    closure (Set.range (fun x : {c : Sandwich q L // sandwichDegree r c = n} →₀ k =>
      RowFinite.act (sandwichDegreeRows r rel n) x)) =
      Set.range (RowFinite.act (sandwichDegreeRows r rel n)) :=
  row_image_closure _

theorem sandwich_degree_actual_closure (r : L → ℤ) (rel : L → q.Path → k) (n : ℤ) :
    Set.range (RowFinite.act (sandwichDegreeRows r rel n)) =
      closure (Set.range (fun f : {c : Sandwich q L // sandwichDegree r c = n} →₀ k =>
        ∑ c ∈ f.support, f c • (fun p : PathDegree q n => actualSandwich rel c.val p.val))) := by
  symm
  simpa only [← sandwich_degree_finite] using sandwich_degree_closure r rel n

#print axioms sandwich_degree_actual_closure
#print axioms differential_degree_apply
#print axioms differential_degree_closed
#print axioms sandwich_degree_apply
#print axioms sandwich_degree_closure
end HigherReconstruction.PCDual.GZ.Literal

