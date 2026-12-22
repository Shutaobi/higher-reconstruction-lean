import HigherReconstruction.D5GeoDensity

/-!
# Strictness of the affine-to-formal map at all powers

A high-order polynomial has no small monomial. This controls the
contraction of every ambient power, not just its radical.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

open OrdinaryFamilyJet

theorem monomial_mem (d : Exp) (a : K) :
    incl (MvPolynomial.monomial d a) ∈ origin K ^ d.degree := by
  rw [incl,MvPolynomial.eval₂Hom_monomial]
  apply Ideal.mul_mem_left
  have aux (s : Finset V) :
      (∏ i ∈ s, (coord i : Poly K)^d i) ∈ origin K ^ (∑ i ∈ s,d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (coord_mem i) _) ih
  exact aux d.support

theorem four_strict (n : ℕ) (p : Four K) (hp : liftPoly p ∈ ordinary K ^ n) :
    incl p ∈ origin K ^ n := by
  have h (d : Exp) (hd : d ∈ p.support) : n ≤ d.degree := by
    by_contra! hl
    apply MvPolynomial.mem_support_iff.mp hd
    exact MvPowerSeries.coeff_of_lt_order
      (lt_of_lt_of_le (ENat.coe_lt_coe.mpr hl) (order_ordinary hp))
  rw [MvPolynomial.as_sum p,map_sum]
  apply Submodule.sum_mem
  intro d hd
  exact Ideal.pow_le_pow_right (h d hd) (monomial_mem d _)

theorem embed_origin : (origin K).map embed = ordinary K := by
  rw [origin,Ideal.map_span,ordinary]
  apply congrArg (Ideal.span (α:=S K))
  ext u
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(embed_coord i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,embed_coord i⟩

theorem embed_pow {n : ℕ} {u : Poly K} (hu : u ∈ origin K ^ n) :
    embed u ∈ ordinary K ^ n := by
  rw [← embed_origin,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hu

theorem embed_strict (n : ℕ) (u : Poly K) :
    embed u ∈ ordinary K ^ n ↔ u ∈ origin K ^ n := by
  refine ⟨fun hu => ?_,embed_pow⟩
  obtain ⟨p,hp⟩ := affine_density n u
  have he := embed_pow hp
  rw [map_sub,embed_incl] at he
  have hl : liftPoly p ∈ ordinary K ^ n := by simpa using Ideal.sub_mem _ hu he
  simpa using Ideal.add_mem _ hp (four_strict n p hl)

theorem embed_dense (n : ℕ) (f : S K) : ∃ u : Poly K, f - embed u ∈ ordinary K ^ n := by
  obtain ⟨p,hp⟩ := formal_density n f
  exact ⟨incl p,by rwa [embed_incl]⟩

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
