import HigherReconstruction.GZLiteralChart
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree degree_append sumCuts sumCuts_congr mul_valid)
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def atTest (v : I) (s : List J) : Test k I J q := Path.atPath q chart.basis v s

theorem at_grade (v : I) (s : List J) :
    atTest (k:=k) (q:=q) v s ∈ inDegree k I J q (-(wordDegree q s : ℤ)) := by
  unfold atTest Path.atPath
  split
  · rw [chart_basis]; exact test_grade k I J q _
  · exact Submodule.zero_mem _

def delta : Test k I J q →ₗ[k] Test k I J q ⊗[k] Test k I J q :=
  Finsupp.linearCombination k fun p =>
    sumCuts (fun l r => atTest p.start l ⊗ₜ[k] atTest (finish q p.start l) r) p.arrows

theorem delta_test (p : q.Path) :
    delta (test k I J q p) =
      sumCuts (fun l r => atTest p.start l ⊗ₜ[k] atTest (finish q p.start l) r) p.arrows := by
  simp [delta,test,Finsupp.linearCombination_single]

theorem cuts_mem {M : Type u} [AddCommGroup M] [Module k M]
    (S : Submodule k M) (f : List J → List J → M) (w : List J)
    (h : ∀ l r, l++r=w → f l r ∈ S) : sumCuts f w ∈ S := by
  induction w generalizing f with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    exact S.add_mem (h [] _ rfl) (ih _ fun l r h' => h (a::l) r (by simp [h']))

variable {D : Discrete k (Test k I J q)}
theorem delta_grade (hd : D.C = inDegree k I J q) {n : ℤ} {x : Test k I J q}
    (hx : x ∈ D.C n) : delta x ∈ (D.tensor D).C n := by
  rw [hd] at hx
  have hx' := (Finsupp.mem_supported ..).mp hx
  rw [← Finsupp.sum_single x,Finsupp.sum,map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have he : Finsupp.single p (x p) = x p • test k I J q p := by simp [test,Finsupp.smul_single]
  rw [he,map_smul,delta_test]
  apply Submodule.smul_mem
  apply cuts_mem
  intro l r hh
  have H := D.tensor_mem D (show atTest p.start l ∈ D.C _ by rw [hd]; exact at_grade _ _)
    (show atTest (finish q p.start l) r ∈ D.C _ by rw [hd]; exact at_grade _ _)
  have H' : -(wordDegree q l:ℤ) + -(wordDegree q r:ℤ) = n := by
    have h := hx' hp
    change degree I J q p = n at h
    unfold degree at h
    rw [← hh,degree_append] at h
    omega
  exact H' ▸ H

def convolution (x y : Dual k (Test k I J q)) : Dual k (Test k I J q) :=
  transpose delta (pairing x y)

theorem coeff_at (x : Dual k (Test k I J q)) (v : I) (s : List J) :
    x (atTest v s) = full q (chart.values x) v s := by
  unfold atTest Path.atPath full
  split
  · exact chart.value _ _
  · exact map_zero _

theorem product_eq (x y : Dual k (Test k I J q)) (p : q.Path) :
    chart.values (convolution x y) p =
      CompletedPathProduct.mul q (full q (chart.values x)) (full q (chart.values y)) p.start p.arrows := by
  rw [chart_test,convolution,transpose_apply,delta_test,Path.map_cuts,CompletedPathProduct.mul]
  exact sumCuts_congr _ fun l r _ => by rw [pairing_apply,coeff_at,coeff_at]

#print axioms delta_grade
#print axioms product_eq
end HigherReconstruction.PCDual.GZ.Literal

