import HigherReconstruction.D5GeoDimensionRoot

/-!
The simple-root criterion is specialized after arbitrary faithful
field extension. The strict inequality is the doubled p inequality,
with no rounding or hidden integrality assumption.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open Weyl GenericDoubleRoot
universe u
variable {K F : Type u} [Field K] [Field F]

def invisible (b : Vec F) (d : Vec ℕ) : Prop := positive d ∧ momentDot b d=0

def criterion (b : Vec F) (d : Vec ℕ) : Prop := invisible b d ∧
  ∀ (n : ℕ), 2≤n → ∀ w : Fin n → Vec ℕ, (∀ i, invisible b (w i)) →
    (∑ i, w i)=d → (∑ i, (2-sq (w i)))<2-sq d

variable [CharZero K] [Algebra (Base K) F]
  (c : K) (inj : Function.Injective (algebraMap (Base K) F))

include inj in
theorem one_root (d : Vec ℕ) :
    invisible (fun i => algebraMap (Base K) F (diskArc c i)) d ↔ d=θ := by
  constructor
  · rintro ⟨⟨i,j,lt,h|h⟩,e₀⟩
    · rw [moment_orthogonal,h,euclidean_minus,← map_sub] at e₀
      exact False.elim (((unique_mirror c i j lt.ne).1).mp (inj (e₀.trans (map_zero _).symm)))
    · rw [moment_orthogonal,h,euclidean_plus,← map_add] at e₀
      have he := ((unique_mirror c i j lt.ne).2).mp (inj (e₀.trans (map_zero _).symm))
      apply orthogonal_injective
      rw [h,θ_orthogonal]
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
  · rintro rfl
    refine ⟨θ_positive,?_⟩
    rw [moment_orthogonal,θ_orthogonal,euclidean_plus,← map_add,
      (unique_mirror c 0 1 (by decide)).2.mpr (Or.inl ⟨rfl,rfl⟩),map_zero]

include inj in
theorem one_criterion (d : Vec ℕ) :
    criterion (fun i => algebraMap (Base K) F (diskArc c i)) d ↔ d=θ := by
  constructor
  · intro h;exact (one_root c inj d).mp h.1
  · rintro rfl
    refine ⟨(one_root c inj θ).mpr rfl,?_⟩
    intro n hn w h hw
    have g (i : Fin n) : w i=θ := (one_root c inj _).mp (h i)
    have z := congrFun hw 0
    simp only [Finset.sum_apply,g,show θ 0=1 from rfl,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] at z
    omega

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
