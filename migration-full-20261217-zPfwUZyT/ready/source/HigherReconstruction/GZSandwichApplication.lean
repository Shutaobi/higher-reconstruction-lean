
import HigherReconstruction.GZSandwichProduct
import HigherReconstruction.GZSandwichClosure
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
universe u
variable {k I J L : Type u} [Field k] [Fintype L] {q : GradedQuiver I J}

def actualSandwich (rel : L → q.Path → k) (c : Sandwich q L) : q.Path → k :=
  prod (Pi.single c.1 1) (prod (rel c.2.1) (Pi.single c.2.2 1))

omit [Fintype L] in
theorem factor_single (c : Sandwich q L) :
    factor c.2.1 (Pi.single c.1 1) (Pi.single c.2.2 1) =
      (Pi.single c 1 : Sandwich q L → k) := by
  funext a
  rcases a with ⟨a,i,b⟩
  rcases c with ⟨c,j,d⟩
  by_cases ha : a=c <;> by_cases hb : b=d <;> by_cases hi : i=j <;>
    simp [factor,Pi.single_apply,ha,hb,hi,Prod.mk.injEq]

theorem pair_delta {S : Type u} [DecidableEq S] (c : S) (v : S →₀ k) :
    RowFinite.pair (Pi.single c 1) v = v c := by
  have h : RowFinite.pair (Pi.single c (1:k)) = Finsupp.lapply c := by
    apply Finsupp.lhom_ext
    intro i a
    by_cases hi : i=c <;> simp [hi,RowFinite.pair_single]
  rw [h,Finsupp.lapply_apply]

theorem column_sandwich (rel : L → q.Path → k) (c : Sandwich q L) (p : q.Path) :
    sandwichRows rel p c = actualSandwich rel c p := by
  have h := congrFun (sandwich_factor rel c.2.1 (Pi.single c.1 1) (Pi.single c.2.2 1)) p
  rw [factor_single] at h
  change RowFinite.pair (Pi.single c 1) (sandwichRows rel p) = actualSandwich rel c p at h
  exact (pair_delta c (sandwichRows rel p)).symm.trans h

theorem finite_sandwich (rel : L → q.Path → k) (f : Sandwich q L →₀ k) :
    RowFinite.act (sandwichRows rel) f = ∑ c ∈ f.support, f c • actualSandwich rel c := by
  funext p
  rw [act_finite_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => congrArg (f c * ·) (column_sandwich rel c p)

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

theorem sandwich_image_eq_closure (rel : L → q.Path → k) :
    Set.range (RowFinite.act (sandwichRows rel)) =
      closure (Set.range (fun f : Sandwich q L →₀ k =>
        ∑ c ∈ f.support, f c • actualSandwich rel c)) := by
  symm
  simpa only [← finite_sandwich] using row_image_closure (sandwichRows rel)

#print axioms column_sandwich
#print axioms sandwich_image_eq_closure
end HigherReconstruction.PCDual.GZ.Literal

