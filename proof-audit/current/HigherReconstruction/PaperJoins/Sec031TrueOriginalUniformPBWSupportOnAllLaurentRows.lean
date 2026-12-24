import HigherReconstruction.PaperJoins.Sec031OriginalTrueAllDegreeShiftedHalfGrid

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open scoped Classical BigOperators
variable {k S T : Type} [Field k] [Fintype S] [DecidableEq S]

/-- A canonical vector extension on all scalar tuples, defined from the
actual integer-valued samples via precisely the original finite weights. -/
def original_grid_vector_extension31 (d : ℕ) (F : (S→ℤ)→(T→₀k)) (z : S→k) : T→₀k :=
  ∑ a : S→Fin (d+1),(∏ i,graphNodeWeight31 d (a i) (z i)) • F (fun i=>(a i).val)

/-- One finite set in the original PBW label type, irrespective of whether
that type is itself finite; it does not depend on the varying periods. -/
def original_grid_universal_support31 (d : ℕ) (F : (S→ℤ)→(T→₀k)) : Finset T := by
  classical
  exact Finset.univ.biUnion (fun a : S→Fin (d+1)=>(F (fun i=>(a i).val)).support)

theorem original_grid_vector_fixed_support31 (d : ℕ) (F : (S→ℤ)→(T→₀k)) (z : S→k) :
    (original_grid_vector_extension31 d F z).support ⊆ original_grid_universal_support31 d F := by
  classical
  intro t ht
  by_contra out
  have vanish (a : S→Fin (d+1)) : (F (fun i=>(a i).val)) t=0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    apply out
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,h⟩
  apply Finsupp.mem_support_iff.mp ht
  simp only [original_grid_vector_extension31,Finsupp.finset_sum_apply,Finsupp.smul_apply,vanish,
    smul_zero,Finset.sum_const_zero]

variable [CharZero k]

theorem original_grid_vector_extension_reads_true_polynomial31 (d : ℕ)
    (F : (S→ℤ)→(T→₀k)) (z : S→k) (t : T) (p : MvPolynomial S k)
    (degree : ∀ i,p.degreeOf i≤d)
    (values : ∀ a : S→Fin (d+1),(F (fun i=>(a i).val)) t=MvPolynomial.eval (fun i=>((a i).val:k)) p) :
    original_grid_vector_extension31 d F z t=MvPolynomial.eval z p := by
  classical
  simp only [original_grid_vector_extension31,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,values]
  simpa only [Pi.zero_apply,zero_add] using
    original_multivariate_graph_nodes_reproduce31 d p degree (0:S→k) z

/-- Even coefficientwise existence alone gives a genuine common finite
support across all integral (including negative) Fourier arguments. This
is what justifies exchanging the inner finite PBW sum with polynomial
continuation when composing two physical Taylor rows. -/
theorem actual_integer_rows_have_uniform_finite_polynomial_support31 (d : ℕ)
    (F : (S→ℤ)→(T→₀k))
    (poly : ∀ t : T,∃ p : MvPolynomial S k,p.totalDegree≤d ∧
      ∀ v : S→ℤ,F v t=MvPolynomial.eval (fun i=>(v i:k)) p) (b : S→ℤ) :
    F b=original_grid_vector_extension31 d F (fun i=>(b i:k)) ∧
        (F b).support ⊆ original_grid_universal_support31 d F := by
  classical
  have same : F b=original_grid_vector_extension31 d F (fun i=>(b i:k)) := by
    ext t
    obtain ⟨p,degree,read⟩ := poly t
    have qr := original_grid_vector_extension_reads_true_polynomial31 d F (fun i=>(b i:k)) t p
      (fun i=>(MvPolynomial.degreeOf_le_totalDegree p i).trans degree)
      (fun a=>by simpa only [Int.cast_natCast] using read (fun i=>(a i).val))
    exact (read b).trans qr.symm
  refine ⟨same,?_⟩
  rw [same]
  exact original_grid_vector_fixed_support31 d F (fun i=>(b i:k))

#print axioms original_grid_vector_extension_reads_true_polynomial31
#print axioms actual_integer_rows_have_uniform_finite_polynomial_support31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
