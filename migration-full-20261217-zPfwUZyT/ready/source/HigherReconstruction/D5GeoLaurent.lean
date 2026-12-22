import HigherReconstruction.HHCOSInput
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
Integer unrolling. Start with a family of subspaces in a single
algebra, not necessarily independent (in the application they repeat
with period two). Keep distinct copies using Laurent monomials.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Unroll
open HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.HHPrimitive.COS
universe u
variable {K W : Type u} [Field K] [Ring W] [Algebra K W]


structure Data (K W : Type u) [Field K] [Ring W] [Algebra K W] where
  V : ℤ → Submodule K W
  one : (1:W) ∈ V 0
  mul : ∀ {i j : ℤ} {x y : W}, x ∈ V i → y ∈ V j → x*y ∈ V (i+j)
  D : ℤ → W →ₗ[K] W
  shift : ∀ {i : ℤ} {x : W}, x ∈ V i → D i x ∈ V (i+1)
  sq : ∀ {i : ℤ} {x : W}, x ∈ V i → D (i+1) (D i x)=0
  rule : ∀ {i j : ℤ} {x y : W}, x ∈ V i → y ∈ V j →
    D (i+j) (x*y) = D i x * y + koszulSign K i • (x * D j y)

abbrev Poly (W : Type u) [Ring W] := AddMonoidAlgebra W ℤ

def mon (K : Type u) [Field K] [Algebra K W] (i : ℤ) : W →ₗ[K] Poly W :=
  AddMonoidAlgebra.lsingle i

theorem mon_hit (i : ℤ) (w : W) : (mon K i w) i = w :=
  Finsupp.single_eq_same
theorem mon_miss {i j : ℤ} (h : i ≠ j) (w : W) : (mon K i w) j = 0 :=
  Finsupp.single_eq_of_ne h.symm
theorem mon_mul (i j : ℤ) (x y : W) : mon K i x * mon K j y = mon K (i+j) (x*y) :=
  AddMonoidAlgebra.single_mul_single _ _ _ _
theorem mon_one : mon K 0 (1:W)=1 := rfl

namespace Data
variable (U : Data K W)

def space : Submodule K (Poly W) where
  carrier := {x | ∀ i : ℤ, x i ∈ U.V i}
  zero_mem' := fun i => (U.V i).zero_mem
  add_mem' := fun hx hy i => (U.V i).add_mem (hx i) (hy i)
  smul_mem' := fun r _ hx i => (U.V i).smul_mem r (hx i)

theorem mon_mem {i : ℤ} {x : W} (h : x ∈ U.V i) : mon K i x ∈ U.space := by
  intro j
  by_cases hj : i=j
  · subst j; rwa [mon_hit]
  · rw [mon_miss hj]; exact (U.V j).zero_mem

theorem induction {p : Poly W → Prop} {a : Poly W} (ha : a ∈ U.space)
    (z : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (mono : ∀ i x, x ∈ U.V i → p (mon K i x)) : p a := by
  have h (s : Finset ℤ) : p (∑ i ∈ s, mon K i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using z
    | @insert j s ne ih =>
      rw [Finset.sum_insert ne]
      exact add _ _ (mono j _ (ha j)) ih
  have hs := h (Finsupp.support a)
  have he : (∑ i ∈ Finsupp.support a, mon K i (a i)) = a := by
    exact Finsupp.sum_single a
  rwa [he] at hs

theorem prod_mem {x y : Poly W} (hx : x ∈ U.space) (hy : y ∈ U.space) :
    x*y ∈ U.space := by
  refine U.induction (p:=fun a => a*y ∈ U.space) hx (by dsimp only;rw [zero_mul];exact U.space.zero_mem)
    (fun a b h g => by dsimp only;rw [add_mul];exact U.space.add_mem h g) ?_
  intro i a ha
  refine U.induction (p:=fun b => mon K i a*b ∈ U.space) hy
    (by dsimp only;rw [mul_zero];exact U.space.zero_mem)
    (fun b c h g => by dsimp only;rw [mul_add];exact U.space.add_mem h g) ?_
  intro j b hb
  rw [mon_mul]
  exact U.mon_mem (U.mul ha hb)

def sheets : Subalgebra K (Poly W) where
  carrier := U.space
  zero_mem' := U.space.zero_mem
  add_mem' := U.space.add_mem
  mul_mem' := U.prod_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one,← mon_one (K:=K)]
    exact U.space.smul_mem r (U.mon_mem U.one)

end Data

end Unroll
end HigherReconstruction.D5Contact.Formal.Geometry
