import HigherReconstruction.PeifferNodeJets

/-! # Polynomial approximation in each order -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]

abbrev Formal (k : Type u) [Field k] := (reflection k).base

theorem even_coeff [NeZero (2:k)] (x : Formal k) (p : Poly)
    (h : coord p x.val ≠ 0) : p ∈ eligible 0 := by
  by_cases hp : (p.2.1+p.2.2)%2=0
  · refine ⟨(p.2.1+p.2.2)/2,?_⟩
    omega
  have hf : negBoth k x.val=x.val := x.property
  have e := coord_neg p x.val
  have hg : p.2.1+p.2.2=2*((p.2.1+p.2.2)/2)+1 := by omega
  rw [hf,hg,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul] at e
  exact (h (cancel_two k _ ((congrArg (· + coord p x.val) e).trans (neg_add_cancel _)))).elim

def box (n : ℕ) : Finset Poly :=
  (Finset.range n).product ((Finset.range (2*n)).product (Finset.range (2*n)))

theorem in_box {n : ℕ} {p : Poly} (h : level p < n) : p ∈ box n := by
  rcases p with ⟨s,a,b⟩
  change s+(a+b)/2 < n at h
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show s<n by omega),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show a<2*n by omega),
      Finset.mem_range.mpr (show b<2*n by omega)⟩⟩

def crop (n : ℕ) (x : Formal k) : Poly →₀ k :=
  ∑ p ∈ box n, Finsupp.single p (coord p x.val)

theorem crop_exact (n : ℕ) (x : Formal k) (p : Poly) (h : level p < n) :
    crop n x p = coord p x.val := by
  rw [crop,Finsupp.finset_sum_apply,Finset.sum_eq_single_of_mem p (in_box h)]
  · exact Finsupp.single_eq_same
  · exact fun _ _ hn => Finsupp.single_eq_of_ne (Ne.symm hn)

theorem crop_mem [NeZero (2:k)] (n : ℕ) (x : Formal k) :
    crop n x ∈ Finsupp.supported k k (eligible 0) := by
  apply Submodule.sum_mem
  intro p _
  by_cases h : coord p x.val = 0
  · rw [h,Finsupp.single_zero]
    exact Submodule.zero_mem _
  · exact Finsupp.single_mem_supported k _ (even_coeff x p h)

theorem approximate [NeZero (2:k)] (n : ℕ) (x : Formal k) :
    ∃ y : cone k, Below n (incl k y) x.val := by
  obtain ⟨a,e⟩ := (convertBasis k 0).surjective ⟨crop n x,crop_mem n x⟩
  let y : cone k := ⟨a.val,(cone_section k _).mpr a.property⟩
  refine ⟨y,fun p hp => ?_⟩
  rw [coeff_incl]
  change forward k 0 a.val p = _
  rw [←read,e]
  exact crop_exact n x p hp

#print axioms approximate
end HigherReconstruction.ResidueDual.Node.Cech

