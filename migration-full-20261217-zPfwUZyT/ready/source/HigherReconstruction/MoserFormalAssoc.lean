import HigherReconstruction.MoserFormalLeibniz

/-! Actual associativity of finite coefficient convolution, proved by
a bijection of the two bracketings of an ordered triple of indices. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow

open Finset Finset.Nat

theorem antidiagonal_assoc {V : Type*} [AddCommMonoid V] (n : ℕ)
    (f : ℕ → ℕ → ℕ → V) :
    (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2) =
      (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2) := by
  classical
  rw [Finset.sum_sigma' (antidiagonal n) (fun p => antidiagonal p.1) (fun p q => f q.1 q.2 p.2),
    Finset.sum_sigma' (antidiagonal n) (fun p => antidiagonal p.2) (fun p q => f p.1 q.1 q.2)]
  refine Finset.sum_bij (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), x.2.2, x.1.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨ij,k⟩,i,j⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hp,hq⟩
    have ep := mem_antidiagonal.mp hp
    have eq := mem_antidiagonal.mp hq
    exact Finset.mem_sigma.mpr ⟨mem_antidiagonal.mpr (by dsimp at ep eq ⊢; omega),
      mem_antidiagonal.mpr rfl⟩
  · rintro ⟨⟨ij,k⟩,i,j⟩ hx ⟨⟨ij',k'⟩,i',j'⟩ hy e
    have e₁ := congrArg (fun x : Σ p : ℕ × ℕ, ℕ × ℕ => x.1.1) e
    have e₂ := congrArg (fun x : Σ p : ℕ × ℕ, ℕ × ℕ => x.2.1) e
    have e₃ := congrArg (fun x : Σ p : ℕ × ℕ, ℕ × ℕ => x.2.2) e
    have ep := mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    have eq := mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    dsimp at e₁ e₂ e₃ ep eq
    subst i'; subst j'; subst k'
    have e₄ : ij = ij' := by omega
    exact congrArg (fun u => (⟨(u,k),(i,j)⟩ : Σ p : ℕ × ℕ, ℕ × ℕ)) e₄
  · rintro ⟨⟨i,jk⟩,j,k⟩ hy
    have ep := mem_antidiagonal.mp (Finset.mem_sigma.mp hy).1
    have eq := mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    refine ⟨⟨(i+j,k),(i,j)⟩,Finset.mem_sigma.mpr ⟨mem_antidiagonal.mpr ?_,mem_antidiagonal.mpr rfl⟩,?_⟩
    · dsimp at ep eq ⊢; omega
    · dsimp at eq ⊢; rw [eq]
  · rintro ⟨⟨ij,k⟩,i,j⟩ _
    rfl

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def compPair : Module.End k V →ₗ[k] Module.End k V →ₗ[k] Module.End k V where
  toFun f :=
    { toFun := fun g => f.comp g, map_add' := by intros; ext; simp, map_smul' := by intros; ext; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def evalPair : Module.End k V →ₗ[k] V →ₗ[k] V := LinearMap.id

theorem comp_conv_assoc (a b c : ℕ → Module.End k V) (n : ℕ) :
    binConv compPair (binConv compPair a b) c n =
      binConv compPair a (binConv compPair b c) n := by
  unfold binConv
  simp only [map_sum, LinearMap.sum_apply]
  exact antidiagonal_assoc n (fun i j k => (a i).comp ((b j).comp (c k)))

theorem eval_conv_assoc (a b : ℕ → Module.End k V) (c : ℕ → V) (n : ℕ) :
    binConv evalPair (binConv compPair a b) c n =
      binConv evalPair a (binConv evalPair b c) n := by
  unfold binConv
  simp only [map_sum, LinearMap.sum_apply]
  exact antidiagonal_assoc n (fun i j k => a i (b j (c k)))

#print axioms antidiagonal_assoc
#print axioms comp_conv_assoc
#print axioms eval_conv_assoc

end HigherReconstruction.Moser.FormalFlow
