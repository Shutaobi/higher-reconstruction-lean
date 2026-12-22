import HigherReconstruction.DiagonalExpLie

/-! # The exact linear term of the action, including ranks zero and one -/
noncomputable section
namespace HigherReconstruction.Characteristic.AlgebraBar
open BarTriangular BarCoderivation BarDesuspension HHBarMap FlowExp
variable {k A : Type*} [Field k] {g : A → ℤ} (B : AlgebraBar k g)
    {p q : ℤ} {w v : B.cycles 0} {r : ℕ}
set_option maxHeartbeats 700000

def series (r : ℕ) (w : B.cycles 0) (p : ℤ) (t : k) : Module.End k (B.HH p) :=
  ∑ n ∈ Finset.range (r/2+1), (t^n / (n.factorial : k)) • (B.ad w p ^ n)

theorem series_apply (r : ℕ) (w : B.cycles 0) (x : B.HH p) (t : k) :
    B.series r w p t x = B.expAt r w x t := by
  simp only [series,expAt,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.pow_apply]

theorem identity_series (r : ℕ) (p : ℤ) (t : k) :
    B.series r 0 p t = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [series_apply,LinearMap.id_apply]
  apply B.exp_fixed
  obtain ⟨a,rfl⟩ := B.cls_surjective p x
  have e : B.chainAd 0 p a = 0 := by
    apply Subtype.ext
    change comm 0 p 0 a.val = 0
    simp [comm]
  rw [ad_mk,e,map_zero]

theorem first_order (h : B.Expires r w) (x : B.HH p) :
    B.expAt r w x (-1) = x - B.ad w p x +
      ∑ n ∈ Finset.range (r/2-1), ((-1:k)^(n+2) / ((n+2).factorial:k)) •
        (⇑(B.ad w p))^[n+2] x := by
  by_cases h₀ : r/2=0
  · have e : B.ad w p x = 0 := h p x 1 (by omega)
    rw [exp_fixed B e,e,h₀]
    simp
  rw [expAt,show r/2+1=(r/2-1)+1+1 by omega,Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [Nat.zero_add,Nat.add_assoc,Nat.reduceAdd,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul,Function.iterate_zero_apply,
    pow_one,Nat.factorial_one,Function.iterate_one,neg_one_smul]
  abel

#print axioms series_apply
#print axioms identity_series
#print axioms first_order
end HigherReconstruction.Characteristic.AlgebraBar
end
