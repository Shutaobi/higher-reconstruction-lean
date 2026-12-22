import HigherReconstruction.DiagonalNormalSingleton
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal

open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable (B : Palette k I) (z : Labels I) (W : ℕ) (U : ℤ → Poly k I → Arrays B)

open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cut_scalar scalarIn)
variable {M : ℕ} (hM : 3 < M) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open CF.Array

open Weight.CellLink (joint joint_eq basisKey component orient key vector)

omit [DecidableEq I] [Fintype I] [CharZero k] in
theorem monomial_power (e : I →₀ ℕ) :
    MvPowerSeries.monomial e (1:k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^e.degree := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.degree_add,pow_add]
    have h := Ideal.mul_mem_mul ha hb
    rwa [MvPowerSeries.monomial_mul_monomial,mul_one] at h
  | single i n =>
    rw [Finsupp.degree_single,← MvPowerSeries.X_pow_eq]
    have h : MvPowerSeries.X i ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) := by
      change ¬IsUnit (MvPowerSeries.X i : MvPowerSeries I k)
      rw [MvPowerSeries.isUnit_iff_constantCoeff,MvPowerSeries.constantCoeff_X]
      exact not_isUnit_zero
    exact Ideal.pow_mem_pow h n

omit [Fintype I] [CharZero k] in
theorem scalar_atom (e : I →₀ ℕ) :
    Weight.source (-(MvPowerSeries.monomial e (1:k))) = keyAtom ⟨∅,1,e⟩ 1 := by
  apply Weight.ext
  rintro ⟨s,r,f⟩
  rw [Weight.source_coeff,map_neg,neg_neg,entry_keyAtom,MvPowerSeries.coeff_monomial]
  by_cases h : s = ∅ ∧ r = 1
  · obtain ⟨rfl,rfl⟩ := h
    simp
  rw [if_neg (show ¬ (s = ∅ ∧ r = 1) from h)]
  symm
  refine if_neg ?_
  intro v
  exact h ⟨congrArg Weight.Key.s v,congrArg Weight.Key.r v⟩

/-- Independent sign check on the one-vertex pure potential row.
The minus sign appears because the Maurer–Cartan source is -u h. -/
theorem singleton_star (e : I →₀ ℕ) (h : 3 ≤ e.degree) :
    singleton B z ⟨∅,1,e⟩ =
      HigherReconstruction.Characteristic.Unfold.lift false B.g B.g 1
        (CF.firstRow B (-MvPowerSeries.monomial e (1:k))) := by
  have hc : -MvPowerSeries.monomial e (1:k) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries I k)^3 :=
    Submodule.neg_mem _ (Ideal.pow_le_pow_right h (monomial_power e))
  have hw : 1 ≤ Weight.wt 4 ⟨∅,1,e⟩ := by
    simp [Weight.wt,Weight.weight,Weight.theta,Weight.eta]
    omega
  rw [singleton_eq B z 4 _ hw]
  have t := actualFirst_scalar B z (M:=4) (by decide) _ hc
  change actualFirst B z 4 1 (Weight.source (-MvPowerSeries.monomial e (1:k))) = _ at t
  rw [scalar_atom] at t
  exact t

#print axioms monomial_power
#print axioms scalar_atom
#print axioms singleton_star

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
