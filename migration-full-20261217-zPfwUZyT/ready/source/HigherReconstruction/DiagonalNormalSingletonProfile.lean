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

theorem singleton_norm (j : Weight.Key I) : Taylor.norm (B.u,0) (singleton B z j) :=
  tail_norm B (singleton_depth B z 1 j)

theorem singleton_profile (j : Weight.Key I) {w : List (B.S × ℤ)} {i : B.S × ℤ}
    (h : i ∈ (singleton B z j w).support) :
    Weight.arity j.s j.e.degree = (w.length:ℤ) ∧
    Taylor.changeExt B w i = Weight.exteriorChange j.s j.e.degree := by
  obtain ⟨⟨⟨N,m⟩,b⟩,ha⟩ := Weight.CellLink.decode_surjective j
  change key m b = j at ha
  subst j
  induction w using List.ofFnRec with
  | h n w =>
    by_cases e : n=N
    · subst n
      rw [Weight.CellLink.key_arity,Weight.CellLink.key_change,List.length_ofFn]
      rw [singleton_read] at h
      refine ⟨rfl,?_⟩
      by_contra ne
      exact Finsupp.mem_support_iff.mp (Finsupp.support_smul h)
        (euler_width B z m b w i (Ne.symm ne))
    rw [singleton_other B z m b e] at h
    simp at h

theorem singleton_support (j : Weight.Key I) {w : List (B.S × ℤ)} {i : B.S × ℤ}
    (h : i ∈ (singleton B z j w).support) :
    Weight.arity j.s j.e.degree = (w.length:ℤ) ∧
    Taylor.changeInt B false w i = Weight.deg j.s j.r + 1 - Weight.arity j.s j.e.degree ∧
    Taylor.changeExt B w i = Weight.exteriorChange j.s j.e.degree := by
  obtain ⟨a,e⟩ := singleton_profile B z j h
  refine ⟨a,?_,e⟩
  rw [a]
  exact change_of_grade B (tail_grade B (singleton_depth B z 1 j)) h

theorem singleton_weight (j : Weight.Key I) {w : List (B.S × ℤ)} {i : B.S × ℤ}
    (h : i ∈ (singleton B z j w).support) :
    Taylor.weight B W false w i = Weight.wt W j := by
  obtain ⟨_,a,e⟩ := singleton_support B z j h
  rw [Taylor.weight,a,e,Weight.wt,Weight.convention]
  ring

#print axioms singleton_support
#print axioms singleton_weight

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
