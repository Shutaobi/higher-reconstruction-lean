import HigherReconstruction.DGWeak

/-!
# Finite control in h-weight for algebraic extension to full series

At fixed h-weight only finitely many products, and at most the
next component of a differential, occur. Thus equality on single
weights extends to full series even without a degree bound.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Pieces
open Products
variable {P : Pieces k}

structure FiniteInput (f : P.Total → P.Total) : Prop where
  additive : ∀ x y, f (x+y) = f x + f y
  bound : ∀ n : ℕ, ∃ m : ℕ, ∀ x y, (∀ j, j≤m → x j = y j) →
    ∀ i, i≤n → f x i = f y i

namespace FiniteInput
variable {f g : P.Total → P.Total}

theorem comp (hf : FiniteInput f) (hg : FiniteInput g) :
    FiniteInput (fun x => g (f x)) where
  additive := by intro x y;rw [hf.additive,hg.additive]
  bound := by
    intro n
    obtain ⟨m,hm⟩ := hg.bound n
    obtain ⟨l,hl⟩ := hf.bound m
    exact ⟨l,fun x y h => hm _ _ (hl x y h)⟩

theorem sum (hf : FiniteInput f) (hg : FiniteInput g) :
    FiniteInput (fun x => f x + g x) where
  additive := by intro x y;rw [hf.additive,hg.additive,add_add_add_comm]
  bound := by
    intro n
    obtain ⟨m,hm⟩ := hf.bound n
    obtain ⟨l,hl⟩ := hg.bound n
    refine ⟨max m l,?_⟩
    intro x y h i hi
    rw [Pi.add_apply,Pi.add_apply,hm x y (fun j hj => h j (by omega)) i hi,
      hl x y (fun j hj => h j (by omega)) i hi]

theorem prodL (p : Products P) (y : P.Total) :
    FiniteInput (fun x => p.prod x y) where
  additive := fun x z => p.prod_add_left x z y
  bound := by
    intro n
    refine ⟨n,?_⟩
    intro x z h i hi
    rw [prod,prod]
    apply Finset.sum_congr rfl
    intro u hu
    have he : u.1+u.2=i := Finset.mem_antidiagonal.mp hu
    rw [h u.1 (by omega)]

theorem prodR (p : Products P) (x : P.Total) :
    FiniteInput (fun y => p.prod x y) where
  additive := p.prod_add_right x
  bound := by
    intro n
    refine ⟨n,?_⟩
    intro y z h i hi
    rw [prod,prod]
    apply Finset.sum_congr rfl
    intro u hu
    have he : u.1+u.2=i := Finset.mem_antidiagonal.mp hu
    rw [h u.2 (by omega)]

theorem derivative (a : Faces P) : FiniteInput a.d where
  additive := map_add _
  bound := by
    intro n
    refine ⟨n+1,?_⟩
    intro x y h i hi
    rw [a.d_apply,a.d_apply,h i (by omega),h (i+1) (by omega)]

def through (n : ℕ) (x : P.Total) : P.Total := ∑ i ∈ Finset.range (n+1), put i (x i)

theorem through_eq (n : ℕ) (x : P.Total) (i : ℕ) (hi : i ≤ n) : through n x i = x i := by
  rw [through,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [put_apply]
  · exact fun j _ h => put_other j i h _
  · intro h;exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem on_sums (hf : FiniteInput f) (s : Finset ℕ) (x : ℕ → P.Total) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have h := hf.additive 0 0
    rw [zero_add] at h
    exact (add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [←h,add_zero]))
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,hf.additive,ih]

theorem spread (hf : FiniteInput f) (hg : FiniteInput g)
    (h : ∀ i x, f (put i x) = g (put i x)) (x : P.Total) : f x = g x := by
  funext n
  obtain ⟨m,hm⟩ := hf.bound n
  obtain ⟨l,hl⟩ := hg.bound n
  let u := through (max m l) x
  have he : f u = g u := by
    unfold u through
    rw [hf.on_sums,hg.on_sums]
    exact Finset.sum_congr rfl (fun i _ => h i _)
  rw [← hm u x (fun j hj => through_eq _ x j (by omega)) n le_rfl,
    ← hl u x (fun j hj => through_eq _ x j (by omega)) n le_rfl,he]

#print axioms spread
#print axioms derivative
#print axioms prodL
end FiniteInput
end Pieces
end HigherReconstruction.PCDual
