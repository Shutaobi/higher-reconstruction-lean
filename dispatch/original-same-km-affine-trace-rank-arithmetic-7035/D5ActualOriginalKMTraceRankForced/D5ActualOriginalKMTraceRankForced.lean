import D5ActualCBHAffineTraceWeights
import D5ActualOriginalKMFiniteMomentPolynomialIso

/-! The actual Cartan coefficients force the unique trace-rank
vector with free rank one on any faithful original field read.
This polynomial comparison neither assumes the ranks nor chooses
a new tilting bundle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open scoped BigOperators
universe u v
variable (K : Type u) [Field K]

private def originalKMMomentRankBasisEval (j : Fin 5) : OriginalParameters K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun i => if i = j then 1 else 0)

private theorem originalKMMomentRankBasisEval_sum (d : Fin 5 → ℕ) (j : Fin 5) :
    originalKMMomentRankBasisEval K j
      (∑ i : Fin 5, (d i : OriginalParameters K) * MvPolynomial.X i) = (d j : K) := by
  have hx (i : Fin 5) :
      originalKMMomentRankBasisEval K j (MvPolynomial.X i) = if i = j then 1 else 0 :=
    MvPolynomial.eval₂Hom_X' _ _ _
  simp only [map_sum, map_mul, map_natCast, hx]
  calc
    _ = (d j : K) * (if j = j then 1 else 0) := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        rw [if_neg hij, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ _)).elim
    _ = _ := by simp

variable [CharZero K]
variable {F : Type v} [CommRing F]

theorem originalKMActualTraceRank_forced (ρ : OriginalParameters K →+* F)
    (inj : Function.Injective ρ) (d : Fin 5 → ℕ)
    (h : ρ (originalKMExtendedMoment K none) +
      ∑ i : Fin 5, (d i : F) * ρ (originalKMExtendedMoment K (some i)) = 0) :
    d = Simples.θ := by
  have hd : originalKMExtendedMoment K none +
      ∑ i : Fin 5, (d i : OriginalParameters K) * originalKMExtendedMoment K (some i) = 0 := by
    apply inj
    simpa only [map_add, map_sum, map_mul, map_natCast, map_zero] using h
  have hθ : originalKMExtendedMoment K none +
      ∑ i : Fin 5, (Simples.θ i : OriginalParameters K) *
        originalKMExtendedMoment K (some i) = 0 := by
    rw [← actualD5FiniteTraceSum_highestRoot]
    exact actualD5AffineMoment_traceExpanded (MvPolynomial.X : Weyl.Vec (OriginalParameters K))
  have hlin :
      (∑ i : Fin 5, (d i : OriginalParameters K) * MvPolynomial.X i) =
        ∑ i : Fin 5, (Simples.θ i : OriginalParameters K) * MvPolynomial.X i := by
    apply (originalKMFiniteMomentEquiv K).injective
    simp only [map_sum, map_mul, map_natCast, originalKMFiniteMomentEquiv_reads]
    exact add_left_cancel (hd.trans hθ.symm)
  funext j
  apply Nat.cast_injective (R := K)
  rw [← originalKMMomentRankBasisEval_sum K d j, ← originalKMMomentRankBasisEval_sum K Simples.θ j, hlin]

#print axioms originalKMActualTraceRank_forced
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
