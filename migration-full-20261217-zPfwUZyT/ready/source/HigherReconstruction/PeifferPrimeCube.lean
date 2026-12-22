import HigherReconstruction.PeifferPrimeLift
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! # A cubic bound on jets rules out chains of four strict prime inclusions -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
  (m : Ideal R) {P Q T U : Ideal R}

abbrev Cube (n : ℕ) := Fin n → Fin n → Fin n → k
abbrev Four (n : ℕ) := Fin n → Cube k n

theorem cube_rank (n : ℕ) : Module.finrank k (Cube k n) = n^3 := by
  simp only [Cube,Module.finrank_pi_fintype,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,pow_succ,pow_zero,one_mul,mul_assoc]

theorem four_rank (n : ℕ) : Module.finrank k (Four k n) = n^3*n := by
  unfold Four
  rw [Module.finrank_pi_fintype]
  simp only [cube_rank,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_comm n (n^3)]

theorem growth [IsNoetherianRing R] (hm : m ≠ ⊤) (p : P.IsPrime) (q : Q.IsPrime)
    (t : T.IsPrime) (u : U.IsPrime) (a : P<Q) (b : Q<T) (c : T<U) (d : U<m) :
    ∃ C : ℕ, ∀ n : ℕ, 0<n → Sep k m P (n*C) (Four k n) := by
  obtain ⟨w,hw⟩ := step k m u d
  obtain ⟨x,hx⟩ := step k m t c
  obtain ⟨y,hy⟩ := step k m q b
  obtain ⟨z,hz⟩ := step k m p a
  refine ⟨1+w+x+y+z,fun n hn => ?_⟩
  simp only [mul_add,mul_one]
  exact hz _ _ n (hy _ _ n (hx _ _ n (hw _ _ n (first k m hm n hn))))

def Cubic : Prop :=
  ∃ b : ℕ, ∀ d : ℕ, ∃ f : R →ₗ[k] Cube k (d*b), ∀ x, f x = 0 → x ∈ m^d

theorem upper [IsNoetherianRing R] (hm : m ≠ ⊤) (jets : Cubic k m)
    (p : P.IsPrime) (q : Q.IsPrime) (t : T.IsPrime) (u : U.IsPrime)
    (a : P<Q) (b : Q<T) (c : T<U) (d : U<m) : False := by
  obtain ⟨C,h⟩ := growth k m hm p q t u a b c d
  obtain ⟨D,j⟩ := jets
  let n := (C*D)^3+1
  have hn : 0<n := Nat.succ_pos _
  obtain ⟨f,hf⟩ := h n hn
  obtain ⟨g,hg⟩ := j (n*C)
  have i : Function.Injective (g.comp f) := by
    intro v w e
    apply sub_eq_zero.mp
    apply hf
    apply Ideal.mem_sup_right
    apply hg
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr e
  have l := LinearMap.finrank_le_finrank_of_injective i
  rw [four_rank,cube_rank,mul_assoc,mul_pow] at l
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_left l (pow_pos hn 3))

#print axioms growth
#print axioms upper
end HigherReconstruction.PrimeGrowth
