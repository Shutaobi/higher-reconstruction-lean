import HigherReconstruction.GZLiteralRows
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def prod (x y : q.Path → k) : q.Path → k :=
  fun p => CompletedPathProduct.mul q (full q x) (full q y) p.start p.arrows

def signed (x : q.Path → k) : q.Path → k :=
  fun p => Discrete.parity k (degree I J q p) * x p

def homogeneous (n : ℤ) (x : q.Path → k) : Prop :=
  ∀ p, degree I J q p ≠ n → x p = 0

def Grade (D : Module.End k (q.Path → k)) : Prop :=
  ∀ n x, homogeneous n x → homogeneous (n+1) (D x)

theorem coeff_single (p : q.Path) (v : Test k I J q) :
    (Finsupp.linearCombination k (Pi.single p (1:k) : q.Path → k)) v = v p := by
  suffices h : Finsupp.linearCombination k (Pi.single p (1:k) : q.Path → k) = Finsupp.lapply p by
    exact LinearMap.congr_fun h v
  apply Finsupp.lhom_ext
  intro i a
  simp only [Finsupp.linearCombination_single,Finsupp.lapply_apply,Finsupp.single_apply,
    Pi.single_apply,smul_eq_mul]
  by_cases h : i=p
  · subst i; simp
  · simp [h]

theorem toTest_apply_test (D : Module.End k (q.Path → k))
    (c : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p))
    (p z : q.Path) :
    toTest D c (test k I J q p) z = D (Pi.single z (1:k) : q.Path → k) p := by
  rw [toTest,test,Finsupp.linearCombination_single,one_smul,← coeff_single z (row D c p),row_eval]
  change D (coordinate (Finsupp.linearCombination k _)) p = _
  rw [coordinate_lc]

theorem toTest_grade (D : Module.End k (q.Path → k))
    (c : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p))
    (g : Grade D) {n : ℤ} {v : Test k I J q} (hv : v ∈ inDegree k I J q n) :
    toTest D c v ∈ inDegree k I J q (n-1) := by
  have ht := (Finsupp.mem_supported ..).mp hv
  rw [← Finsupp.sum_single v,Finsupp.sum,map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have e : Finsupp.single p (v p) = v p • test k I J q p := by simp [test,Finsupp.smul_single]
  rw [e,map_smul]
  apply Submodule.smul_mem
  apply (Finsupp.mem_supported ..).mpr
  intro z hz
  change degree I J q z = n-1
  by_contra he
  have H := Finsupp.mem_support_iff.mp hz
  rw [toTest_apply_test] at H
  apply H
  have hδ : homogeneous (degree I J q z) (Pi.single z (1:k) : q.Path → k) := by
    intro p h
    have hp : p ≠ z := fun h' => h (congrArg (degree I J q) h')
    simp [hp]
  apply g _ _ hδ p
  have h := ht hp
  change degree I J q p = n at h
  omega

#print axioms toTest_grade
end HigherReconstruction.PCDual.GZ.Literal

