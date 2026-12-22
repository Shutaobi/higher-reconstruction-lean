import HigherReconstruction.ContactCliffordSigns

/-! The filtration inequalities used in Proposition 3.1 are arithmetic
statements about the unmarked, absolutely graded Hochschild complex. -/

namespace HigherReconstruction.ContactFormal.Clifford

def weight (M arity liep exterior : ℤ) : ℤ :=
  M * (arity - 1 - liep) + exterior

def internal (arity liep : ℤ) : ℤ := liep + 1 - arity

theorem weight_in_internal (M arity p a : ℤ) :
    weight M arity p a = -(M * internal arity p) + a := by
  simp only [weight,internal]
  ring

theorem weight_insert (M k l p q a b : ℤ) :
    weight M (k + l - 1) (p+q) (a+b) = weight M k p a + weight M l q b := by
  simp only [weight]
  ring

theorem bounded_arity (M l k p a w : ℤ) (hM : l < M)
    (ha : -(l*k) ≤ a) (hw : weight M k p a = w) :
    k ≤ (w+M*(1+p)) / (M-l) := by
  apply (Int.le_ediv_iff_mul_le (by omega)).mpr
  unfold weight at hw
  linarith [show k*(M-l) = M*(k-1-p)-l*k+M*(1+p) by ring]

theorem unary_raising_positive (M a : ℤ) (ha : 0 < a) :
    0 < weight M 1 0 a := by simpa [weight] using ha

theorem higher_positive (M l k a : ℤ) (hl : 0 ≤ l) (hM : 3*(l+1) < M)
    (hk : 2 ≤ k) (ha : -(l*k) ≤ a) :
    0 < weight M k 0 a := by
  have e : 0 < (M-2*l)*(k-1) := mul_pos (by linarith) (by omega)
  have f : 0 ≤ l*(k-2) := mul_nonneg hl (by omega)
  simp only [weight,sub_zero]
  linarith [show M*(k-1)-l*k = (M-2*l)*(k-1)+l*(k-2) by ring]

theorem potential_positive (M d : ℤ) (hM : 3 < M) (hd : 3 ≤ d) :
    0 < weight M d 1 (-d) := by
  have h : 0 < (M-3)*(d-2) := mul_pos (by omega) (by omega)
  unfold weight
  linarith [show M*(d-1-1)+ -d = (M-3)*(d-2)+2*(d-3) by ring]

#print axioms bounded_arity
#print axioms higher_positive
#print axioms potential_positive
end HigherReconstruction.ContactFormal.Clifford
