import HigherReconstruction.PeifferNodeCechProduct
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Actual subrings on the two affine charts -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]
abbrev Laurent := AddMonoidAlgebra k Weight

def mon (p : Weight) : Laurent k := AddMonoidAlgebra.single p 1

theorem mon_add (p q : Weight) : mon k p*mon k q=mon k (p+q) := by
  rw [mon,mon,AddMonoidAlgebra.single_mul_single,one_mul]
  rfl

theorem mon_zero : mon k 0=1 := rfl

theorem mon_power (p : Weight) (n : ℕ) : mon k p ^ n = mon k (n • p) := by
  rw [mon,AddMonoidAlgebra.single_pow,one_pow]
  rfl

theorem regular (p : Weight) : Function.Injective (mon k p * ·) := by
  intro x y h
  apply Finsupp.ext
  intro q
  have f (z : Laurent k) : (mon k p*z) (p+q)=z q := by
    exact (AddMonoidAlgebra.single_mul_apply_aux (x:=z) (r:=1)
      (show ∀ m ∈ z.support, p+m=p+q ↔ m=q from fun _ _ => add_right_inj p)).trans (one_mul _)
  exact (f x).symm.trans ((congrArg (fun z : Laurent k => z (p+q)) h).trans (f y))

def region (Z : Set Weight) (hz : 0 ∈ Z) (ha : ∀ p ∈ Z, ∀ q ∈ Z,p+q ∈ Z) :
    Subalgebra k (Laurent k) where
  carrier := {x | (x : Weight →₀ k) ∈ Finsupp.supported k k Z}
  algebraMap_mem' c := Finsupp.single_mem_supported k c hz
  add_mem' h g := (Finsupp.supported k k Z).add_mem h g
  mul_mem' := by
    intro x y h g
    change mul k x y ∈ Finsupp.supported k k Z
    rw [mul_sum]
    refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
    exact Finsupp.single_mem_supported _ _ (ha _ ((Finsupp.mem_supported k _).mp h hp)
      _ ((Finsupp.mem_supported k _).mp g hq))

theorem region_le (Z : Set Weight) (hz : 0 ∈ Z) (ha : ∀ p ∈ Z, ∀ q ∈ Z,p+q ∈ Z)
    (B : Subalgebra k (Laurent k)) (h : ∀ p ∈ Z, mon k p ∈ B) :
    region k Z hz ha ≤ B := by
  intro f g
  rw [←AddMonoidAlgebra.sum_single f]
  apply B.sum_mem
  intro p hp
  have i : p ∈ Z := (Finsupp.mem_supported k _).mp g hp
  have e : f p • mon k p = AddMonoidAlgebra.single p (f p) := by
    change f p • (Finsupp.single p 1 : Weight →₀ k) = Finsupp.single p (f p)
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [←e]
  exact B.smul_mem (h p i) _

def chartU : Subalgebra k (Laurent k) :=
  region k left (by exact (show (0:ℤ) ≤ 0 from le_rfl)) (by
    intro p hp q hq
    exact add_nonneg (show 0 ≤ p.2.2 from hp) (show 0 ≤ q.2.2 from hq))

def chartW : Subalgebra k (Laurent k) :=
  region k (right 0) (by simp [right]) (by
    simp only [right,Set.mem_setOf_eq,Prod.snd_add,Prod.fst_add]
    intros;omega)

def cone : Subalgebra k (Laurent k) := chartU k ⊓ chartW k

theorem cone_mon (p : Weight) (h : p ∈ left ∩ right 0) : mon k p ∈ cone k :=
  ⟨Finsupp.single_mem_supported k 1 h.1,Finsupp.single_mem_supported k 1 h.2⟩

theorem cone_section (x : Laurent k) : x ∈ cone k ↔ (x : Weight →₀ k) ∈ Common k 0 := by
  rw [Common,Finsupp.supported_inter]
  rfl

#print axioms region_le
#print axioms regular
end HigherReconstruction.ResidueDual.Node.Cech
