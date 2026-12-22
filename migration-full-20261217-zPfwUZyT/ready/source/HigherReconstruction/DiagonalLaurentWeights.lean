import HigherReconstruction.DiagonalKoszulComparison
import HigherReconstruction.ExteriorFiniteBasis

/-!
# Actual degree slices of a Laurent-linear endomorphism algebra (§2)

Only u has degree 2. The base A, including the independent ratio s, is
in degree zero. If basis i has degree −w i, an entry in row i and column j
of a degree-n map has Laurent exponent (n + w i − w j)/2. Odd numerators
force the entry to vanish. No specialization of either parameter is made.
-/

namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian
variable {A : Type*} [CommRing A]

def Mono (n : ℤ) (x : Periodic A) : Prop := ∀ q : ℤ, 2*q ≠ n → x q = 0

namespace Mono
variable {x y : Periodic A} {n m : ℤ}

theorem zero (n : ℤ) : Mono n (0 : Periodic A) := fun _ _ => rfl
theorem single (a : A) (q : ℤ) (h : 2*q = n) : Mono n (AddMonoidAlgebra.single q a) := by
  intro j hj
  rw [AddMonoidAlgebra.single_apply, if_neg]
  exact fun he => hj (he ▸ h)
theorem base (a : A) : Mono 0 (algebraMap A (Periodic A) a) := single a 0 (by decide)
theorem one : Mono 0 (1 : Periodic A) := single 1 0 (by decide)
theorem add (hx : Mono n x) (hy : Mono n y) : Mono n (x+y) := by
  intro q h
  change x q + y q = 0
  rw [hx q h, hy q h, zero_add]
theorem neg (hx : Mono n x) : Mono n (-x) := by
  intro q h
  rw [AddMonoidAlgebra.neg_apply, hx q h, neg_zero]
theorem sub (hx : Mono n x) (hy : Mono n y) : Mono n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
theorem sum {B : Type*} [Fintype B] (f : B → Periodic A) (h : ∀ i, Mono n (f i)) :
    Mono n (∑ i, f i) := by
  classical
  suffices ∀ s : Finset B, Mono n (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem pack (hx : Mono n x) : x = AddMonoidAlgebra.single (n/2) (x (n/2)) := by
  apply AddMonoidAlgebra.ext
  intro q
  rw [AddMonoidAlgebra.single_apply]
  split
  · next h => rw [h]
  · next h => exact hx q (by omega)

theorem odd_zero (hx : Mono n x) (hn : 2 * (n/2) ≠ n) : x = 0 := by
  rw [hx.pack, hx (n/2) hn, AddMonoidAlgebra.single_zero]

theorem mul (hx : Mono n x) (hy : Mono m y) : Mono (n+m) (x*y) := by
  by_cases hn : 2 * (n/2) = n
  · by_cases hm : 2 * (m/2) = m
    · rw [hx.pack, hy.pack, AddMonoidAlgebra.single_mul_single]
      apply single
      omega
    · rw [hy.odd_zero hm, mul_zero]; exact zero _
  · rw [hx.odd_zero hn, zero_mul]; exact zero _

end Mono

variable {B M : Type*} [AddCommGroup M] [Module (Periodic A) M]

def degree (b : Module.Basis B (Periodic A) M) (w : B → ℤ) (n : ℤ)
    (f : Module.End (Periodic A) M) : Prop :=
  ∀ i j, Mono (n + w i - w j) (b.repr (f (b j)) i)

namespace degree
variable {b : Module.Basis B (Periodic A) M} {w : B → ℤ} {n m : ℤ}
    {f g : Module.End (Periodic A) M}

theorem zero (b : Module.Basis B (Periodic A) M) (w : B → ℤ) (n : ℤ) : degree b w n 0 := by
  intro i j
  simp only [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  exact Mono.zero _

theorem add (hf : degree b w n f) (hg : degree b w n g) : degree b w n (f+g) := by
  intro i j
  rw [LinearMap.add_apply, map_add, Finsupp.add_apply]
  exact (hf i j).add (hg i j)

theorem neg (hf : degree b w n f) : degree b w n (-f) := by
  intro i j
  rw [LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
  exact (hf i j).neg

theorem sub (hf : degree b w n f) (hg : degree b w n g) : degree b w n (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul [Fintype B] (hf : degree b w n f) (hg : degree b w m g) :
    degree b w (n+m) (f*g) := by
  classical
  intro i j
  rw [← LinearMap.toMatrix_apply b b (f*g), LinearMap.toMatrix_mul, Matrix.mul_apply]
  apply Mono.sum
  intro k
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    show n + m + w i - w j = (n + w i - w k) + (m + w k - w j) by omega]
  exact (hf i k).mul (hg k j)

theorem scalar {a : Periodic A} (ha : Mono m a) (hf : degree b w n f) :
    degree b w (m+n) (a • f) := by
  intro i j
  rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    show m + n + w i - w j = m + (n + w i - w j) by omega]
  exact ha.mul (hf i j)

theorem transport {N : Type*} [AddCommGroup N] [Module (Periodic A) N]
    (e : M ≃ₗ[Periodic A] N) (g : Module.End (Periodic A) N)
    (comm : ∀ x, g (e x) = e (f x)) (hf : degree b w n f) : degree (b.map e) w n g := by
  intro i j
  rw [Module.Basis.map_apply, comm, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact hf i j

end degree

#print axioms Mono.pack
#print axioms degree.mul

end
end HigherReconstruction.DiagonalWeights

