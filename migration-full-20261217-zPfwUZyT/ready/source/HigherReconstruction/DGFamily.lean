import HigherReconstruction.DGWindow

/-!
# Weak dependence of the completed product on either variable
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


namespace Responsive

theorem sum {I : Type*} (s : Finset I) (f : I → Dual k V → Dual k W)
    (hf : ∀ i, Responsive (f i)) : Responsive (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero k V W
  | insert i s hi h => simpa only [Finset.sum_insert hi] using (hf i).add h

end Responsive

namespace Pieces
open Products Responsive
variable {P : Pieces k}

def Family (f : Dual k V → P.Total) : Prop :=
  ∀ i, Responsive (fun x => f x i)

namespace Family
variable {f g : Dual k V → P.Total}

theorem through {u : Dual k W → Dual k V} (hf : Family f) (hu : Responsive u) :
    Family (fun x => f (u x)) := fun i => hu.then_map (hf i)

theorem add (hf : Family f) (hg : Family g) : Family (fun x => f x + g x) :=
  fun i => (hf i).add (hg i)

theorem single (P : Pieces k) (n : ℕ) : Family (put (P:=P) n) := by
  intro i
  by_cases h : n=i
  · subst i
    simp only [put_apply]
    exact Responsive.id k _
  · simp only [put_other n i h]
    exact Responsive.zero k _ _

theorem prodL (hf : Family f) (p : Products P) (y : P.Total) :
    Family (fun x => p.prod (f x) y) := by
  intro n
  refine Responsive.sum (k:=k) (V:=V) (W:=(P.word n).V) (Finset.antidiagonal n)
    (fun a (x : Dual k V) => put (P:=P) (a.1+a.2) (p.mul a.1 a.2 (f x a.1) (y a.2)) n) ?_
  intro a
  exact ((single P (a.1+a.2)).through
    ((hf a.1).then_map (mulL (p.split a.1 a.2) (y a.2)))) n

theorem prodR (hf : Family f) (p : Products P) (y : P.Total) :
    Family (fun x => p.prod y (f x)) := by
  intro n
  refine Responsive.sum (k:=k) (V:=V) (W:=(P.word n).V) (Finset.antidiagonal n)
    (fun a (x : Dual k V) => put (P:=P) (a.1+a.2) (p.mul a.1 a.2 (y a.1) (f x a.2)) n) ?_
  intro a
  exact ((single P (a.1+a.2)).through
    ((hf a.2).then_map (mulR (p.split a.1 a.2) (y a.1)))) n

theorem derivative (hf : Family f) (a : Cuts P) :
    Family (fun x => a.faces.d (f x)) := by
  intro i
  exact ((hf i).then_map (pre (P.word i).data.d)).add
    ((hf (i+1)).then_map (pre (a.next i).e))

theorem dense {f g : Dual k (V ⊗[k] W) → P.Total}
    (hf : Family f) (hg : Family g) (h : ∀ x y, f (pairing x y) = g (pairing x y))
    (z : Dual k (V ⊗[k] W)) : f z = g z := by
  funext i
  exact (hf i).dense (hg i) (fun x y => congrFun (h x y) i) z

#print axioms prodL
#print axioms derivative
#print axioms dense
end Family
end Pieces
end HigherReconstruction.PCDual
