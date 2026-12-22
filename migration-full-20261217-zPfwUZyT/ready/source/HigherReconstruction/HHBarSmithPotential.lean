import HigherReconstruction.HHBarSmithDisc
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! The Taylor disc really starts at n=2 for a minimal operation. -/

namespace Smith
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem term_zero (m : List A → Letters k A) (θ : I → Letters k A) (b : A) :
    term m θ b 0 = 0 := by
  have h : taylor m (1 : Words k A) = 0 := by
    rw [← word_nil,taylor_word]
  simp [term,inputs,h]

theorem term_one {m : List A → Letters k A} (hm : ∀ a, m [a] = 0)
    (θ : I → Letters k A) (b : A) : term m θ b 1 = 0 := by
  have h : (taylor m).comp letter = 0 := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply,letter_single,map_smul,taylor_word,hm,smul_zero,
      LinearMap.zero_apply]
  have e (x : Letters k A) : taylor m (letter x) = 0 := LinearMap.congr_fun h x
  simp [term,inputs,List.ofFn_succ,e]

theorem coefficient_formula {m : List A → Letters k A} (hm : ∀ a, m [a] = 0)
    (θ : I → Letters k A) (b : A) (n : ℕ) :
    MvPowerSeries.homogeneousComponent n (disc m θ b) =
      if n < 2 then 0 else ∑ a : Fin n → I,
        MvPowerSeries.C (taylor m (inputs θ (List.ofFn a)) b) * ∏ j, MvPowerSeries.X (a j) := by
  rw [component]
  split
  · next e =>
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
    · exact term_zero _ _ _
    · exact term_one hm _ _
  · exact Finset.sum_congr rfl fun a _ => monomial_formula a _

theorem unique {m : List A → Letters k A} (θ : I → Letters k A)
    {v : A → MvPowerSeries I k} :
    disc m θ = v ↔ ∀ b n, term m θ b n = MvPowerSeries.homogeneousComponent n (v b) := by
  constructor
  · rintro rfl b n
    exact (component _ _ _ _).symm
  · intro h
    funext b
    apply MvPowerSeries.ext
    intro α
    change MvPowerSeries.coeff α (term m θ b α.degree) = _
    rw [h,MvPowerSeries.coeff_homogeneousComponent,if_pos rfl]

end Smith

#print axioms Smith.coefficient_formula
#print axioms Smith.unique
end HigherReconstruction.Characteristic.Unfold
