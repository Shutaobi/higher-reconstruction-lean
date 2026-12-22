import HigherReconstruction.FPMap
import HigherReconstruction.FPScalar

/-!
# An I-power torsion diagram kills long paths in the doubled D₅ graph
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



variable (D : Diagram b S)

theorem append_block {x y : S} {m n : ℕ}
    (last : ∀ z : S, z ∈ scalar I S → Halt D n (x*z))
    (init : Halt (under D (reduce I S)) m (reduce I S y)) :
    Halt D (m+n) (x*y) := by
  induction m generalizing y with
  | zero =>
    rw [Halt,reduce_zero] at init
    rw [Nat.zero_add]
    exact last y init
  | succ m ih =>
    rw [Nat.succ_add,Halt]
    intro a
    rw [mul_assoc]
    apply ih
    rw [map_mul]
    exact follow init a

theorem halt_scalar (hb : ∀ i, b i ∈ I) (n : ℕ)
    (hz : ∀ x : S, x ∈ scalar (I^n) S → x = 0) :
    Halt D (12*n) 1 := by
  have block : Halt (under D (reduce I S)) 12 (reduce I S 1) := by
    rw [map_one]
    exact halt (centered _ (fun i => scalar_zero S (hb i)))
  suffices h : ∀ m k : ℕ, m + k = n → ∀ x : S, x ∈ scalar (I^k) S →
      Halt D (12*m) x by
    apply h n 0 rfl
    simpa only [one_smul] using (scalar_smul
      (show (1:R) ∈ I^0 by simp) (1:S))
  intro m
  induction m with
  | zero =>
    intro k e x hx
    rw [Nat.zero_add] at e
    rw [Nat.mul_zero,Halt]
    exact hz x (e ▸ hx)
  | succ m ih =>
    intro k e x hx
    rw [Nat.mul_succ,Nat.add_comm,←mul_one x]
    apply append_block D _ block
    intro z hz'
    apply ih (k+1) (by omega)
    rw [pow_succ]
    exact scalar_product hx hz'

theorem halt_of_zero (hb : ∀ i, b i ∈ I) (n : ℕ)
    (hz : ∀ r ∈ I^n, algebraMap R S r = 0) :
    Halt D (12*n) 1 := by
  apply halt_scalar D hb
  intro x hx
  rw [mem_scalar] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [Algebra.smul_def,hz _ hr,zero_mul]
  · intro x y hx hy;rw [hx,hy,zero_add]

theorem halt_mod (hb : ∀ i, b i ∈ I) (n : ℕ) :
    Halt (under D (reduce (I^n) S)) (12*n) 1 :=
  halt_of_zero _ hb n (fun _ hr => scalar_zero _ hr)

#print axioms halt_mod
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

