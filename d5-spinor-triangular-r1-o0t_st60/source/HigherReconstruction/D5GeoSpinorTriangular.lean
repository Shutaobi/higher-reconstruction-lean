import HigherReconstruction.D5GeoSpinorPivot

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorTriangular
open SpinorPivot (hpoly ypoly fpoly gpoly flat)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
abbrev Index := Bool × ℕ × ℕ

def degree (d : Index) : ℕ :=
  3+2*d.1.toNat+6*d.2.1+4*d.2.2

def pivot (d : Index) : ℕ := 2*d.2.2+d.1.toNat

def word (ell : K) (d : Index) : MvPolynomial Bool K :=
  hpoly^d.2.1*ypoly^d.2.2*(if d.1 then gpoly ell else fpoly ell)

private theorem pivot_inj {d e : Index} (hD : degree d=degree e) (hp : pivot d=pivot e) :
    d=e := by
  rcases d with ⟨x,i,j⟩
  rcases e with ⟨y,k,l⟩
  cases x <;> cases y <;>
    simp only [degree,pivot,Bool.toNat,Bool.cond_true,Bool.cond_false] at hD hp
  · have hj : j=l := by omega
    have hi : i=k := by omega
    simp [hi,hj]
  · omega
  · omega
  · have hj : j=l := by omega
    have hi : i=k := by omega
    simp [hi,hj]

private theorem below (ell : K) (d : Index) (m : ℕ) (hm : m < pivot d) :
    (flat (word ell d)).coeff m=0 := by
  rcases d with ⟨x,i,j⟩
  cases x
  · exact (SpinorPivot.lowest_F ell i j).1 m (by simpa [pivot] using hm)
  · exact (SpinorPivot.lowest_G ell i j).1 m (by simpa [pivot] using hm)

private theorem at_pivot (ell : K) (d : Index) :
    (flat (word ell d)).coeff (pivot d)=1 := by
  rcases d with ⟨x,i,j⟩
  cases x
  · simpa [word,pivot] using (SpinorPivot.lowest_F ell i j).2
  · simpa [word,pivot] using (SpinorPivot.lowest_G ell i j).2

theorem finite_independent (ell : K) (s : Finset Index) (N : ℕ)
    (c : Index → K) (hD : ∀ d ∈ s, degree d=N)
    (hz : ∑ d ∈ s, MvPolynomial.C (c d)*word ell d=0) :
    ∀ d ∈ s, c d=0 := by
  classical
  intro d hd
  by_contra hdc
  let live := s.filter fun j => c j ≠ 0
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image live pivot
    ⟨d,Finset.mem_filter.mpr ⟨hd,hdc⟩⟩
  have hl : m∈s ∧ c m≠0 := Finset.mem_filter.mp hm
  have hflatC (t : K) : flat (MvPolynomial.C t) = Polynomial.C t := by
    simpa only [Polynomial.algebraMap_eq] using MvPolynomial.algHom_C flat t
  have read : (∑ j ∈ s, (Polynomial.C (c j)*flat (word ell j)).coeff (pivot m))=0 := by
    have he := congrArg (fun p => flat p) hz
    simp only [map_sum,map_mul,hflatC,map_zero] at he
    simpa only [Polynomial.finset_sum_coeff,Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial K => p.coeff (pivot m)) he
  rw [Finset.sum_eq_single m] at read
  · rw [Polynomial.coeff_C_mul,at_pivot,mul_one] at read
    exact hl.2 read
  · intro j hj hjm
    rw [Polynomial.coeff_C_mul]
    by_cases h : c j=0
    · rw [h,zero_mul]
    · have le : pivot m≤pivot j := hmin j (Finset.mem_filter.mpr ⟨hj,h⟩)
      have ne : pivot m≠pivot j := fun h => hjm
        (pivot_inj ((hD m hl.1).trans (hD j hj).symm) h).symm
      rw [below ell j (pivot m) (lt_of_le_of_ne le ne),mul_zero]
  · intro h
    exact (h hl.1).elim

#print axioms finite_independent
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorTriangular
end
