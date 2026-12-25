import HigherReconstruction.PaperJoins.Sec081FiniteD5RootNormalizerSignedPermutation

/-! The elementary Gram normalization before the finite D5 calculation.
The invariance inputs are the actual action on basis vectors of the
permutation matrices and the TWO-coordinate sign changes in W(D5).
They are exactly the equations obtained from L normalizing W:
L^t L is W invariant. No desired signed permutation matrix is supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KMActualCartan81
open scoped BigOperators
set_option autoImplicit false

def actualD5BasisFlipSign81 (a b i : Fin 5) : ℂ :=
  if i=a ∨ i=b then -1 else 1

def actualD5ColumnGram81 (L : Fin 5 → Fin 5 → ℂ) (i j : Fin 5) : ℂ :=
  ∑ r,L r i * L r j

def ActualD5WeylInvariantGram81 (L : Fin 5 → Fin 5 → ℂ) : Prop :=
  (∀ a b : Fin 5,a ≠ b → ∀ i j : Fin 5,
    actualD5BasisFlipSign81 a b i * actualD5BasisFlipSign81 a b j *
      actualD5ColumnGram81 L i j = actualD5ColumnGram81 L i j) ∧
  (∀ (p : Equiv.Perm (Fin 5)) (i j : Fin 5),
    actualD5ColumnGram81 L (p i) (p j) = actualD5ColumnGram81 L i j)

/-- The scalar Gram law is deduced from the actual D5 generators,
rather than supplied as a hidden scalar normalization assumption. -/
theorem actualD5GramScalarOfWeylInvariance81
    (L : Fin 5 → Fin 5 → ℂ) (h : ActualD5WeylInvariantGram81 L) :
    ∀ i j : Fin 5,
      actualD5ColumnGram81 L i j =
      if i=j then actualD5ColumnGram81 L 0 0 else 0 := by
  classical
  intro i j
  by_cases hij : i=j
  · subst j
    simpa using (h.2 (Equiv.swap i 0) i i).symm
  · obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 5,k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    have hx := h.1 i k hki.symm i j
    have hx' : -actualD5ColumnGram81 L i j = actualD5ColumnGram81 L i j := by
      have hji : j ≠ i := fun e => hij e.symm
      have hjk : j ≠ k := fun e => hkj e.symm
      simpa [actualD5BasisFlipSign81,hji,hjk] using hx
    rw [if_neg hij]
    have hz : (2:ℂ)*actualD5ColumnGram81 L i j=0 := by
      calc
        2*actualD5ColumnGram81 L i j =
            actualD5ColumnGram81 L i j+actualD5ColumnGram81 L i j := by ring
        _ = -actualD5ColumnGram81 L i j+actualD5ColumnGram81 L i j :=
          congrArg (fun x => x+actualD5ColumnGram81 L i j) hx'.symm
        _ = 0 := by ring
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The scalar cannot vanish for a matrix of an actual linear
automorphism. Right spanning and the nonzero first column are the
independent elementary linear consequences of invertibility. -/
theorem actualD5GramScalarNonzeroOfActualBasisSpan81
    (L : Fin 5 → Fin 5 → ℂ) (h : ActualD5WeylInvariantGram81 L)
    (span : ∀ r : Fin 5,∃ v : Fin 5 → ℂ,∀ i,
      (∑ j,L i j*v j) = if i=r then 1 else 0)
    (nz : ∃ r : Fin 5,L r 0≠0) : actualD5ColumnGram81 L 0 0≠0 := by
  classical
  intro hz
  obtain ⟨r,hr⟩ := nz
  obtain ⟨v,hv⟩ := span r
  have hG (j : Fin 5) : actualD5ColumnGram81 L 0 j=0 := by
    rw [actualD5GramScalarOfWeylInvariance81 L h,hz]
    simp
  have hs : ∑ j : Fin 5, actualD5ColumnGram81 L 0 j*v j=0 := by simp [hG]
  have hread : ∑ j : Fin 5, actualD5ColumnGram81 L 0 j*v j = L r 0 := by
    calc
      _ = ∑ j : Fin 5,∑ s : Fin 5,L s 0*(L s j*v j) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold actualD5ColumnGram81
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = ∑ s : Fin 5,∑ j : Fin 5,L s 0*(L s j*v j) := by rw [Finset.sum_comm]
      _ = ∑ s : Fin 5,L s 0*(∑ j : Fin 5,L s j*v j) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
      _ = L r 0 := by simp [hv,mul_ite]
  exact hr (hread.symm.trans hs)

/-- The transpose also normalizes W. Applying the same invariance
to both matrices gives the identical scalar by their trace. -/
theorem actualD5ColumnAndRowGramSameScalar81
    (L : Fin 5 → Fin 5 → ℂ) (h : ActualD5WeylInvariantGram81 L)
    (ht : ActualD5WeylInvariantGram81 (fun i j => L j i)) :
    ∀ i j, actualD5ColumnGram81 (fun i j => L j i) i j =
      if i=j then actualD5ColumnGram81 L 0 0 else 0 := by
  classical
  have htrace : (∑ i : Fin 5,actualD5ColumnGram81 L i i) =
      (∑ i : Fin 5,actualD5ColumnGram81 (fun i j => L j i) i i) := by
    unfold actualD5ColumnGram81
    rw [Finset.sum_comm]
  have htrace' : (∑ _i : Fin 5,actualD5ColumnGram81 L 0 0) =
      (∑ _i : Fin 5,actualD5ColumnGram81 (fun i j => L j i) 0 0) := by
    calc
      _ = ∑ i : Fin 5,actualD5ColumnGram81 L i i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [actualD5GramScalarOfWeylInvariance81 L h i i,if_pos rfl]
      _ = ∑ i : Fin 5,actualD5ColumnGram81 (fun i j => L j i) i i := htrace
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [actualD5GramScalarOfWeylInvariance81 (fun i j => L j i) ht i i,if_pos rfl]
  have h5 : (5:ℂ)*actualD5ColumnGram81 L 0 0 =
      5*actualD5ColumnGram81 (fun i j => L j i) 0 0 := by
    simpa [nsmul_eq_mul] using htrace'
  have heq := mul_left_cancel₀ (show (5:ℂ)≠0 by norm_num) h5
  intro i j
  rw [actualD5GramScalarOfWeylInvariance81 _ ht,← heq]

def actualD5ScaleMatrix81 (L : Fin 5 → Fin 5 → ℂ) (c : ℂ) :
    Fin 5 → Fin 5 → ℂ := fun i j => c⁻¹*L i j

/-- The choice c is a genuine nonzero square root of the common Gram
scalar, available over the original field C; the normalized column
and row laws are computed on the literal scaled matrix. -/
theorem actualD5ScaledMatrixGramOfGivenSquareRoot81
    (L : Fin 5 → Fin 5 → ℂ) (h : ActualD5WeylInvariantGram81 L)
    (ht : ActualD5WeylInvariantGram81 (fun i j => L j i))
    (c : ℂ) (hc : c≠0) (hc₂ : c^2=actualD5ColumnGram81 L 0 0) :
    (∀ i j,actualD5ColumnGram81 (actualD5ScaleMatrix81 L c) i j =
      if i=j then 1 else 0) ∧
    (∀ i j,actualD5ColumnGram81 (fun i j => actualD5ScaleMatrix81 L c j i) i j =
      if i=j then 1 else 0) := by
  classical
  have scale (M : Fin 5 → Fin 5 → ℂ) (i j : Fin 5) :
      actualD5ColumnGram81 (actualD5ScaleMatrix81 M c) i j =
        (c⁻¹*c⁻¹)*actualD5ColumnGram81 M i j := by
    unfold actualD5ColumnGram81 actualD5ScaleMatrix81
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hinv : (c⁻¹*c⁻¹)*actualD5ColumnGram81 L 0 0=1 := by
    rw [← hc₂]
    calc
      _ = (c⁻¹*c)*(c⁻¹*c) := by ring
      _ = 1 := by simp [hc]
  constructor
  · intro i j
    rw [scale,actualD5GramScalarOfWeylInvariance81 L h]
    split <;> simp [hinv]
  · intro i j
    change actualD5ColumnGram81 (actualD5ScaleMatrix81 (fun i j => L j i) c) i j = _
    rw [scale,actualD5ColumnAndRowGramSameScalar81 L h ht]
    split <;> simp [hinv]

#print axioms actualD5GramScalarOfWeylInvariance81
#print axioms actualD5GramScalarNonzeroOfActualBasisSpan81
#print axioms actualD5ColumnAndRowGramSameScalar81
#print axioms actualD5ScaledMatrixGramOfGivenSquareRoot81
end HigherReconstruction.D5ActualAffine.KMActualCartan81
end
