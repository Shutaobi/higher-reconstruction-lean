import HigherReconstruction.HHBarDiscSymmetric
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Reconstruction of a formal coefficient from symmetrized first-graph
coefficients. Ordered lists are used only to display each commutative monomial;
no step divides by an unknown count of distinct orderings. -/

namespace Smith
variable {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ} [CharZero k]

theorem coeff_sum (m : List A → Letters k A) (θ : I → Letters k A) (b : A)
    (α : I →₀ ℕ) (d : Fin α.degree → I) (hd : ind d = α)
    (v : k) (e : ∀ a : Fin α.degree → I, ind a = α →
      taylor m (inputs θ (List.ofFn a)) b = v * symmetric k d a) :
    MvPowerSeries.coeff α (disc m θ b) = v := by
  change MvPowerSeries.coeff α (term m θ b α.degree) = v
  rw [term,map_sum]
  refine Eq.trans ?_ (sym_sum d v)
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPowerSeries.coeff_monomial,hd]
  split
  · next h => exact e a h.symm
  · rfl

/-- A single adjacent transposition gives the quadratic cancellation,
whenever the two-letter pairing is alternating. -/
theorem second {m : List A → Letters k A} {θ : I → Letters k A}
    (h : ∀ i j, taylor m (inputs θ [i,j]) + taylor m (inputs θ [j,i]) = 0) (b : A) :
    term m θ b 2 = 0 := by
  let σ := Equiv.swap (0:Fin 2) 1
  let p := Equiv.arrowCongr σ (Equiv.refl I)
  let v : (Fin 2 → I) → MvPowerSeries I k := fun a =>
    MvPowerSeries.monomial (ind a) (taylor m (inputs θ (List.ofFn a)) b)
  have e (a : Fin 2 → I) : v a + v (p a) = 0 := by
    have c : ind (p a) = ind a := ind_perm a σ.symm
    have t : List.ofFn (p a) = [a 1,a 0] := by
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
      change [a (σ.symm 0), a (σ.symm 1)] = _
      simp [σ]
    have s : List.ofFn a = [a 0,a 1] := by
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero];rfl
    unfold v
    rw [c,s,t,← map_add,← Finsupp.add_apply,h,Finsupp.zero_apply,map_zero]
  have e' : (∑ a, v a) + ∑ a, v a = 0 := by
    calc
      _ = (∑ a, v a) + ∑ a, v (p a) := by rw [Equiv.sum_comp p v]
      _ = 0 := by simp only [← Finset.sum_add_distrib,e,Finset.sum_const_zero]
  change (∑ a, v a) = 0
  apply MvPowerSeries.ext
  intro α
  have z := congrArg (MvPowerSeries.coeff α) e'
  rw [map_add,← two_mul,map_zero] at z
  rw [map_zero]
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

end Smith
#print axioms Smith.coeff_sum
#print axioms Smith.second
end HigherReconstruction.Characteristic.Unfold
