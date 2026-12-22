import HigherReconstruction.PeifferPrimeOrder
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A chain of strict primes produces independent adic boxes
The constant lost in cancelling a parameter does not depend on
the length of the row. This permits t copies at linear total cost. -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
  (m : Ideal R) {P Q : Ideal R}

def Sep (P : Ideal R) (d : ℕ) (V : Type u) [AddCommGroup V] [Module k V] : Prop :=
  ∃ f : V →ₗ[k] R, ∀ x, f x ∈ P ⊔ m^d → x=0

theorem step [IsNoetherianRing R] (hp : P.IsPrime) (pq : P<Q) :
    ∃ c : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module k V] (d t : ℕ),
      Sep k m Q d V → Sep k m P (d+t*c) (Fin t → V) := by
  obtain ⟨x,hq,hx⟩ := SetLike.exists_of_lt pq
  obtain ⟨c,hc⟩ := cancel_order m hp hx
  refine ⟨c,?_⟩
  intro V _ _ d t hf
  obtain ⟨f,hf⟩ := hf
  induction t with
  | zero => exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩
  | succ t ih =>
    obtain ⟨g,hg⟩ := ih
    let tail : (Fin (t+1) → V) →ₗ[k] (Fin t → V) :=
      { toFun := fun v i => v i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let head : (Fin (t+1) → V) →ₗ[k] V := LinearMap.proj 0
    refine ⟨f.comp head + (LinearMap.mul k R x).comp (g.comp tail),fun v hv => ?_⟩
    change f (v 0)+x*g (tail v) ∈ P ⊔ m^(d+t.succ*c) at hv
    rw [Nat.succ_mul,←Nat.add_assoc] at hv
    have hz : v 0 = 0 := by
      apply hf
      have i : P ⊔ m^(d+t*c+c) ≤ Q ⊔ m^d :=
        sup_le_sup pq.le (Ideal.pow_le_pow_right (by omega))
      exact (Ideal.add_mem_iff_left _ (Ideal.mem_sup_left
        (Q.mul_mem_right (g (tail v)) hq))).mp (i hv)
    rw [hz,map_zero,zero_add] at hv
    have ht : tail v = 0 := hg _ (hc _ _ hv)
    exact funext (Fin.cases hz (fun i => congrFun ht i))

theorem first (hm : m ≠ ⊤) (n : ℕ) (hn : 0 < n) : Sep k m m n k := by
  refine ⟨Algebra.linearMap k R,fun a ha => ?_⟩
  rw [sup_eq_left.mpr (Ideal.pow_le_self hn.ne')] at ha
  by_contra e
  exact hm (m.eq_top_of_isUnit_mem ha ((isUnit_iff_ne_zero.mpr e).map (algebraMap k R)))

#print axioms step
#print axioms first
end HigherReconstruction.PrimeGrowth
