import HigherReconstruction.DiagonalNormalFirstAtoms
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

/- The two tests involve only finite words. The first is the prescribed
Euler-marked formula; the second asserts arity support on the same key. -/
variable (read : ∀ (p : ℤ) {n : ℕ} (m : Cell I n) (b : ℤ × Finset I) (t : k),
    Weight.deg (key m b).s (key m b).r = p → 1 ≤ Weight.wt W (key m b) →
    ∀ w : Fin n → B.S × ℤ, U p (keyAtom (key m b) t) (List.ofFn w) =
      (Weight.χ k (reorderEuler z (key m b)) * t) • eulerTerm B z m b w)
    (other : ∀ (p : ℤ) {N : ℕ} (l : Cell I N) (b : ℤ × Finset I) (t : k),
      Weight.deg (key l b).s (key l b).r = p → 1 ≤ Weight.wt W (key l b) →
      ∀ {n : ℕ}, n ≠ N → ∀ w : Fin n → B.S × ℤ, U p (keyAtom (key l b) t) (List.ofFn w) = 0)
include read other

theorem atom_identity (p : ℤ) (j : Weight.Key I) (t : k)
    (hj : Weight.deg j.s j.r = p) (hw : 1 ≤ Weight.wt W j) :
    U p (keyAtom j t) = actualFirst B z W p (keyAtom j t) := by
  obtain ⟨⟨⟨N,m⟩,b⟩,ha⟩ := Weight.CellLink.decode_surjective j
  change key m b = j at ha
  subst j
  have h : Weight.deg (key m b).s (key m b).r = p+1-1 := by omega
  funext v
  induction v using List.ofFnRec with
  | h n w =>
    by_cases e : n = N
    · subst n
      rw [read p m b t hj hw w]
      have u := first_monomial B z W m b t h hw w
      rw [add_sub_cancel_right] at u
      exact u.symm
    rw [other p m b t hj hw e w]
    have u := first_other B z W m b t h hw e w
    rw [add_sub_cancel_right] at u
    exact u.symm

omit read other

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem keyAtom_scale (j : Weight.Key I) (t : k) :
    keyAtom j t = t • keyAtom j (1:k) := by
  apply Weight.ext
  intro i
  rw [map_smul,entry_keyAtom,entry_keyAtom]
  split <;> simp


variable (scale : ∀ p (a : k) (x : Poly k I), x ∈ Weight.space k I W p 1 →
    U p (a • x) = a • U p x)
    (read1 : ∀ (p : ℤ) {n : ℕ} (m : Cell I n) (b : ℤ × Finset I),
    Weight.deg (key m b).s (key m b).r = p → 1 ≤ Weight.wt W (key m b) →
    ∀ w : Fin n → B.S × ℤ, U p (keyAtom (key m b) 1) (List.ofFn w) =
      Weight.χ k (reorderEuler z (key m b)) • eulerTerm B z m b w)
    (other1 : ∀ (p : ℤ) {N : ℕ} (l : Cell I N) (b : ℤ × Finset I),
      Weight.deg (key l b).s (key l b).r = p → 1 ≤ Weight.wt W (key l b) →
      ∀ {n : ℕ}, n ≠ N → ∀ w : Fin n → B.S × ℤ, U p (keyAtom (key l b) 1) (List.ofFn w) = 0)
include scale read1 other1

theorem atom_identity_one (p : ℤ) (j : Weight.Key I) (t : k)
    (hj : Weight.deg j.s j.r = p) (hw : 1 ≤ Weight.wt W j) :
    U p (keyAtom j t) = actualFirst B z W p (keyAtom j t) := by
  apply atom_identity B z W U _ _ p j t hj hw
  · intro p n m b t hj hw w
    rw [keyAtom_scale,scale p t _ (keyAtom_mem W _ _ hj hw),Pi.smul_apply,
      read1 p m b hj hw w,smul_smul,mul_comm]
  · intro p N l b t hj hw n e w
    rw [keyAtom_scale,scale p t _ (keyAtom_mem W _ _ hj hw),Pi.smul_apply,
      other1 p l b hj hw e w,smul_zero]

#print axioms atom_identity
#print axioms keyAtom_scale
#print axioms atom_identity_one

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
