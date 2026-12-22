import HigherReconstruction.HHBarSmithSum
import Mathlib.RingTheory.MvPowerSeries.Order
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-!
## The actual disc as a vector of formal power series

One arity at a time, sum over *ordered* inputs of the universal vector
∑ tᵢ θᵢ. Every output letter is retained; the potential is not defined
by erasing other possible components. The finiteness is coefficientwise,
without imposing finite determinacy, isolatedness, or an arity cutoff.
-/

namespace Smith
variable {I : Type*} [Fintype I] [DecidableEq I]

def ind {n : ℕ} (a : Fin n → I) : I →₀ ℕ :=
  ∑ j, Finsupp.single (a j) 1

theorem ind_degree {n : ℕ} (a : Fin n → I) : (ind a).degree = n := by
  have e (s : Finset (Fin n)) : (∑ j ∈ s, Finsupp.single (a j) (1:ℕ)).degree = s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.sum_insert hj,Finsupp.degree_add,Finsupp.degree_single,
        ih,Finset.card_insert_of_notMem hj,add_comm]
  simpa only [ind,Finset.card_univ,Fintype.card_fin] using e Finset.univ

theorem monomial_formula {n : ℕ} (a : Fin n → I) (c : k) :
    MvPowerSeries.monomial (ind a) c = MvPowerSeries.C c * ∏ j, MvPowerSeries.X (a j) := by
  have e (s : Finset (Fin n)) : MvPowerSeries.monomial
      (∑ j ∈ s, Finsupp.single (a j) 1) (1:k) = ∏ j ∈ s, MvPowerSeries.X (a j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.prod_insert hj,← ih,MvPowerSeries.X,
        MvPowerSeries.monomial_mul_monomial,one_mul]
  rw [← e,← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial,mul_one,zero_add]
  rfl

def inputs (θ : I → Letters k A) (w : List I) : Words k A :=
  (w.map (letter ∘ θ)).prod

theorem inputs_zero {θ : I → Letters k A} (hθ : ∀ i, ∀ a ∈ (θ i).support, g a = 0)
    (w : List I) : inputs θ w ∈ Homogeneous k g 0 := by
  induction w with
  | nil => exact word_grade g []
  | cons i w ih => exact grade_mul (letter_grade (hθ i)) ih

def term (m : List A → Letters k A) (θ : I → Letters k A) (b : A) (n : ℕ) :
    MvPowerSeries I k :=
  ∑ a : Fin n → I, MvPowerSeries.monomial (ind a) (taylor m (inputs θ (List.ofFn a)) b)

def disc (m : List A → Letters k A) (θ : I → Letters k A) (b : A) :
    MvPowerSeries I k := fun α => MvPowerSeries.coeff α (term m θ b α.degree)

theorem component (m : List A → Letters k A) (θ : I → Letters k A) (b : A) (n : ℕ) :
    MvPowerSeries.homogeneousComponent n (disc m θ b) = term m θ b n := by
  apply MvPowerSeries.ext
  intro α
  rw [MvPowerSeries.coeff_homogeneousComponent]
  split
  · next e =>
    rw [MvPowerSeries.coeff_apply,disc,e]
  · next e =>
    rw [term,map_sum]
    symm
    apply Finset.sum_eq_zero
    intro a _
    exact MvPowerSeries.coeff_monomial_ne (fun h : α = ind a =>
      e ((congrArg Finsupp.degree h).trans (ind_degree a))) _

theorem adjustment (g : A → ℤ) (m : List A → Letters k A)
    {θ : I → Letters k A} (hθ : ∀ i, ∀ a ∈ (θ i).support, g a = 0) (b : A) :
    disc (adjust g m) θ b = -disc m θ b := by
  have e (n : ℕ) : term (adjust g m) θ b n = -term m θ b n := by
    unfold term
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [degree_one g m (inputs_zero hθ _),Finsupp.neg_apply,map_neg]
  apply MvPowerSeries.ext
  intro α
  rw [map_neg,MvPowerSeries.coeff_apply,MvPowerSeries.coeff_apply,disc,disc,e,map_neg]

end Smith
#print axioms Smith.monomial_formula
#print axioms Smith.component
#print axioms Smith.adjustment
end HigherReconstruction.Characteristic.Unfold
