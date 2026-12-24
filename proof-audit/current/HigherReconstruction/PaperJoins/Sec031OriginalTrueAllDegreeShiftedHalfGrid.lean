import HigherReconstruction.PaperJoins.Sec031OddCliffordPhysicalGridAffineFirstMoments
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open scoped Classical BigOperators
variable {k S : Type} [Field k] [CharZero k] [Fintype S] [DecidableEq S]

private theorem true_shifted_power_at_original_nodes31 (d e : ℕ) (he : e≤d) (q z : k) :
    (∑ a : Fin (d+1),graphNodeWeight31 d a z*(q+(a.val:k))^e)=(q+z)^e := by
  let f := ((Polynomial.X:Polynomial k)+Polynomial.C q)^e
  have deg : f.natDegree≤d := by
    calc
      f.natDegree ≤ e*((Polynomial.X:Polynomial k)+Polynomial.C q).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d := by rw [Polynomial.natDegree_X_add_C,Nat.mul_one]; exact he
  have H := literal_graph_nodes_interpolate31 d f deg z
  simpa only [f,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    add_comm q] using H

private theorem true_multivariate_monomial_grid31 (d : ℕ) (e : S→₀ℕ) (he : ∀ i,e i≤d)
    (q z : S→k) :
    (∑ a : S→Fin (d+1), (∏ i,graphNodeWeight31 d (a i) (z i))*
      (∏ i,(q i+((a i).val:k))^(e i)))=∏ i,(q i+z i)^(e i) := by
  classical
  let F (i : S) (v : Fin (d+1)) := graphNodeWeight31 d v (z i)*(q i+(v.val:k))^(e i)
  have fact (a : S→Fin (d+1)) : (∏ i,F i (a i))=
      (∏ i,graphNodeWeight31 d (a i) (z i))*(∏ i,(q i+((a i).val:k))^(e i)) := by
    simp only [F,Finset.prod_mul_distrib]
  simp_rw [←fact]
  rw [←Fintype.prod_sum F]
  apply Finset.prod_congr rfl
  intro i hi
  exact true_shifted_power_at_original_nodes31 d (e i) (he i) (q i) (z i)

/-- The exact physical product weights reproduce *any* multivariate polynomial
whose degree in each ground coordinate is at most the actual grid width.
There is no fictitious single-vertex width restriction, and all recenterings
of the genuine grid are allowed. -/
theorem original_multivariate_graph_nodes_reproduce31 (d : ℕ) (p : MvPolynomial S k)
    (hp : ∀ i,p.degreeOf i≤d) (q z : S→k) :
    (∑ a : S→Fin (d+1), (∏ i,graphNodeWeight31 d (a i) (z i))*
      MvPolynomial.eval (fun i=>q i+((a i).val:k)) p)=MvPolynomial.eval (fun i=>q i+z i) p := by
  classical
  simp only [MvPolynomial.eval_eq',Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have pull (a : S→Fin (d+1)) :
      (∏ i,graphNodeWeight31 d (a i) (z i))*
        (p.coeff e*(∏ i,(q i+((a i).val:k))^(e i)))=
        p.coeff e*((∏ i,graphNodeWeight31 d (a i) (z i))*(∏ i,(q i+((a i).val:k))^(e i))) := by ring
  simp_rw [pull]
  rw [←Finset.mul_sum,true_multivariate_monomial_grid31 d e
    (fun i=>(MvPolynomial.monomial_le_degreeOf i he).trans (hp i)) q z]

/-- The actual odd grid samples at floor(b/2)+a and reconstructs at b/2,
including negative odd periods in every slot. For source length n and
ground arity m one sets d=2(n-1)+m; the premise is just the standard
total-degree bound on the actual raw graph coefficient polynomial. -/
theorem original_all_degree_raw_polynomial_at_actual_half_grid31 (d : ℕ)
    (p : MvPolynomial S k) (hp : p.totalDegree≤d) (b : S→ℤ) :
    (∑ a : S→Fin (d+1), (∏ i,graphNodeWeight31 d (a i) (((b i%2:ℤ):k)/2))*
      MvPolynomial.eval (fun i=>((b i/2+((a i).val:ℤ):ℤ):k)) p)=
        MvPolynomial.eval (fun i=>(b i:k)/2) p := by
  have atHalf (i : S) : ((b i/2:ℤ):k)+((b i%2:ℤ):k)/2=(b i:k)/2 := by
    have h : 2*((b i/2:ℤ):k)+((b i%2:ℤ):k)=(b i:k) := by
      exact_mod_cast (show 2*(b i/2)+b i%2=b i by omega)
    linear_combination h/2
  have res := original_multivariate_graph_nodes_reproduce31 d p
    (fun i=>(MvPolynomial.degreeOf_le_totalDegree p i).trans hp)
    (fun i=>((b i/2:ℤ):k)) (fun i=>((b i%2:ℤ):k)/2)
  simpa only [Int.cast_add,Int.cast_natCast,atHalf] using res

#print axioms original_multivariate_graph_nodes_reproduce31
#print axioms original_all_degree_raw_polynomial_at_actual_half_grid31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
