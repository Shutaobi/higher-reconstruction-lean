import HigherReconstruction.DiagonalMixedHom

/-!
# Two closed-point stabilizations with their independent periods

For any F with zero constant coefficient, first construct a decomposition
F = ∑ Xᵢ bᵢ. For the following curvature and homotopy calculation the
stronger assumption bᵢ ∈ (X) is not required. The same b is specialized
on the two coordinate systems. All subsequent statements work for every
such decomposition, not only for the chosen one.
-/

namespace HigherReconstruction.DiagonalMixed
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights

variable {A I : Type*} [CommRing A] [Fintype I]

def Splits (F : MvPowerSeries I A) (b : I → MvPowerSeries I A) : Prop :=
  (∑ i, X i * b i) = F

theorem exists_splitting (F : MvPowerSeries I A) (hF : constantCoeff F = 0) :
    ∃ b, Splits F b := by
  have h : F ∈ DiagonalPowerBoxes.powers A Finset.univ 0 := by
    apply (DiagonalPowerBoxes.mem_powers _ _ _).mpr
    intro m hm
    have he : m = 0 := Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hm i (Finset.mem_univ _))
    rw [he,coeff_zero_eq_constantCoeff,hF]
  simp only [DiagonalPowerBoxes.powers, Finset.coe_univ, Set.image_univ, zero_add,pow_one] at h
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPowerSeries I A)
    (v := fun i : I => (X i : MvPowerSeries I A))).mp h
  exact ⟨b,by simpa only [Splits,smul_eq_mul, mul_comm] using hb⟩

def rowAll (x : I → A) : Module.Dual A (I → A) :=
  ∑ i, x i • LinearMap.proj i

theorem rowAll_apply (x v : I → A) : rowAll x v = ∑ i, x i * v i := by
  simp only [rowAll,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

theorem rowAll_basis [DecidableEq I] (x : I → A) (i : I) :
    rowAll x (Pi.single i 1) = x i := by
  rw [rowAll_apply,Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem rowAll_const (x : I → A) :
    constDual (rowAll (fun i => algebraMap A (Periodic A) (x i))) := by
  intro v hv
  rw [rowAll_apply]
  exact Mono.sum _ fun i => (Mono.base (x i)).mul (hv i)

omit [Fintype I] in
theorem basis_zero [DecidableEq I] (A : Type*) [CommRing A] (i j : I) :
    Mono 0 ((Pi.single i 1 : W A I) j) := by
  by_cases h : j = i
  · subst j; rw [Pi.single_eq_same]; exact Mono.one
  · rw [Pi.single_eq_of_ne h]; exact Mono.zero _

variable {k : Type*} [Field k]
    {F : MvPowerSeries I (Periodic k)} (b : I → MvPowerSeries I (Periodic k))
    (a : I → Coeff k I) (s : Coeff k I)

def vector (i : I) : S k I := period * put (s * subst a (b i))

def point : End (Coeff k I) I :=
  factorization (rowAll (fun i => put (a i))) (vector b a s)

theorem point_odd : parity (point b a s) = -point b a s := factorization_odd _ _

theorem point_degree : wt 1 (point b a s) :=
  factorization_pi _ _ (rowAll_const a) fun i =>
    (show Mono 2 (period (k := k) (I := I)) from Mono.single _ _ (by decide)).mul (Mono.base _)

theorem point_square (hb : Splits F b) (ha : HasSubst a) :
    point b a s * point b a s = scalar (period * put (s * subst a F)) := by
  rw [point,factorization_square,rowAll_apply]
  apply congrArg scalar
  have hs : (∑ i, a i * subst a (b i)) = subst a F := by
    have he := congrArg (substAlgHom ha) hb
    simpa only [map_sum,map_mul,substAlgHom_apply,subst_X ha] using he
  rw [← hs,Finset.mul_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vector,map_mul]
  rw [mul_left_comm, mul_left_comm (put (a i))]

theorem point_kill [DecidableEq I] (i : I) :
    delta (point b a s) (wedge (Pi.single i 1)) = scalar (put (a i)) := by
  rw [point,delta_wedge,rowAll_basis]

#print axioms exists_splitting
#print axioms point_degree
#print axioms point_square
#print axioms point_kill
end
end HigherReconstruction.DiagonalMixed

