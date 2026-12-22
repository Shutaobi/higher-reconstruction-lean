import D5ActualOriginalKMExtendedMoment

/-! Varying the other finite linear moment coordinates of a marked
simple-root wall separates any trace relation on that wall. The
statement is polynomial algebra; it does not choose a tilting object. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def actualKMMomentMask (j : Fin 5) : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun k => if k = j then 0 else MvPolynomial.X k)

theorem actualKMMomentMask_X (j k : Fin 5) :
    actualKMMomentMask K j (MvPolynomial.X k) = if k = j then 0 else MvPolynomial.X k :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualKMMomentMask_trace_support
    (j : Fin 5) (d : Fin 5 → K)
    (h : (∑ k : Fin 5, MvPolynomial.C (d k) * actualKMMomentMask K j (MvPolynomial.X k)) = 0)
    (k : Fin 5) (hk : k ≠ j) : d k = 0 := by
  let e : MvPolynomial (Fin 5) K →+* K :=
    MvPolynomial.eval₂Hom (RingHom.id K) (fun i => if i = k then 1 else 0)
  have hC (i : Fin 5) : e (MvPolynomial.C (d i)) = d i := MvPolynomial.eval₂Hom_C _ _ _
  have hp (i : Fin 5) :
      e (actualKMMomentMask K j (MvPolynomial.X i)) = if i = k then 1 else 0 := by
    rw [actualKMMomentMask_X]
    by_cases hi : i = j
    · subst i
      rw [if_pos rfl, map_zero, if_neg (Ne.symm hk)]
    · rw [if_neg hi]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  have hz := congrArg (fun f : MvPolynomial (Fin 5) K => e f) h
  have hsum : (∑ i : Fin 5, d i * (if i = k then 1 else 0)) = 0 := by
    simpa only [map_sum, map_mul, hC, hp, map_zero] using hz
  have hs : (∑ i : Fin 5, d i * (if i = k then 1 else 0)) = d k := by
    calc
      _ = d k * (if k = k then 1 else 0) := by
        apply Finset.sum_eq_single k
        · intro i _ hi
          rw [if_neg hi, mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      _ = _ := by simp
  exact hs.symm.trans hsum

#print axioms actualKMMomentMask_X
#print axioms actualKMMomentMask_trace_support
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
