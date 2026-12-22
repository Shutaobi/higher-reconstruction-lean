import HigherReconstruction.QDFinal

/-!
# Normalized cyclic potential, projection and order
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

/-- The n-th component is a linear combination of composable closed
words of exactly length n, and it is zero for n < 3. -/
def cycles (k : Type u) [Field k] (n : ℕ) : Submodule k (Poly k J) :=
  Submodule.span k {p | ∃ w, HigherReconstruction.CompletedGinzburg.Closed q w ∧ w.length = n ∧ 3 ≤ n ∧ p = word k w}

def Normal (W : Series k J) : Prop := ∀ n, W n ∈ cycles q k n

theorem atLeastTwo (n : ℕ) : cycles q k n ≤ cyclesAtLeastTwo q k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hc,hn,h,rfl⟩
  exact Submodule.subset_span ⟨w,hc,by omega,rfl⟩

theorem weightLength (w : List J) : wt (fun _ => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [wt,ih,List.length_cons,Nat.add_comm 1]

theorem graded (W : Series k J) (h : Normal q W) : Graded (fun _ => 1) W := by
  intro n
  suffices cycles q k n ≤ homogeneous k (fun _ => 1) n from this (h n)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,hn,_,rfl⟩
  exact word_mem _ _ ((weightLength w).trans hn)

theorem minimal {W : Series k J} (h : Normal q W) (n : ℕ) (hn : n < 3) :
    W n = 0 := by
  suffices cycles q k n ≤ ⊥ from this (h n)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,_,hw,_⟩;omega

/-- Reduced alphabet represented by extension by zero. -/
def cut (W : Series k J) : Series k J := eraseSeries (survives q e) W

theorem cut_normal {W : Series k J} (h : Normal q W) :
    Normal q (cut q e W) := by
  intro n
  suffices cycles q k n ≤ (cycles q k n).comap (eraseBad (survives q e) k) from this (h n)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hc,hn,ha,rfl⟩
  change eraseBad (survives q e) k (word k w) ∈ cycles q k n
  rw [erase_word]
  split
  · exact Submodule.subset_span ⟨w,hc,hn,ha,rfl⟩
  · exact (cycles _ _ _).zero_mem

theorem cut_idem (W : Series k J) : cut q e (cut q e W) = cut q e W :=
  funext fun n => erase_same _ (W n)

theorem cut_class (W : Series k J) (n : ℕ) :
    trace k J (cut q e W n) = eraseCyc (survives q e) k (trace k J (W n)) :=
  (erase_trace _ (W n)).symm

#print axioms cut_normal
#print axioms cut_class
#print axioms minimal
end HigherReconstruction.PCDual.GZ
