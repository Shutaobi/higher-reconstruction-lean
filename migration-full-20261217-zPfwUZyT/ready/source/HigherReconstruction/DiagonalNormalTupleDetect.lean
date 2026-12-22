import HigherReconstruction.DiagonalNormalAtomDetect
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
open scoped Classical
variable {p r : ℤ} {x : Poly k I}

/-- Detection on finitely many input places, with possibly different
degrees. The tuples may have infinite series entries. Only one-place
continuity (at positive inputs in all the other places) is used. -/
theorem vanishes_on_tuples (side : Side) (n : ℕ) (p : Fin n → ℤ) (q : ℤ)
    (Z : (Fin n → Poly k I) → Arrays B) (hW : 1 < W)
    (add : ∀ x : Fin n → Poly k I, (∀ i, x i ∈ Weight.space k I W (p i) 1) →
      ∀ i (a b : Poly k I), a ∈ Weight.space k I W (p i) 1 →
        b ∈ Weight.space k I W (p i) 1 →
        Z (Function.update x i (a+b)) = Z (Function.update x i a) + Z (Function.update x i b))
    (filtered : ∀ x : Fin n → Poly k I, (∀ i, x i ∈ Weight.space k I W (p i) 1) →
      ∀ (i : Fin n) {r : ℤ} {a : Poly k I}, 1 ≤ r → a ∈ Weight.space k I W (p i) r →
        Z (Function.update x i a) ∈ tail B side W r q)
    (atoms : ∀ (j : Fin n → Weight.Key I) (t : Fin n → k),
      (∀ i, Weight.deg (j i).s (j i).r = p i) → (∀ i, 1 ≤ Weight.wt W (j i)) →
      Z (fun i => keyAtom (j i) (t i)) = 0)
    (x : Fin n → Poly k I) (hx : ∀ i, x i ∈ Weight.space k I W (p i) 1) :
    Z x = 0 := by
  have replace (s : Finset (Fin n)) (v : Fin n → Poly k I)
      (hv : ∀ i, v i ∈ Weight.space k I W (p i) 1)
      (h : ∀ i, i ∉ s → ∃ (j : Weight.Key I) (t : k),
        Weight.deg j.s j.r = p i ∧ 1 ≤ Weight.wt W j ∧ v i = keyAtom j t) :
      Z v = 0 := by
    induction s using Finset.induction_on generalizing v with
    | empty =>
      choose j t hj hw he using (fun i => h i (Finset.notMem_empty i))
      rw [show v = (fun i => keyAtom (j i) (t i)) from funext he]
      exact atoms j t hj hw
    | @insert i s hi ih =>
      have a : ∀ (j : Weight.Key I) (t : k), Weight.deg j.s j.r = p i →
          1 ≤ Weight.wt W j → Z (Function.update v i (keyAtom j t)) = 0 := by
        intro j t hj hw
        apply ih
        · intro l
          by_cases e : l=i
          · subst l
            rw [Function.update_self]
            exact keyAtom_mem W j t hj hw
          rw [Function.update_of_ne e]
          exact hv l
        · intro l hl
          by_cases e : l=i
          · subst l
            exact ⟨j,t,hj,hw,Function.update_self ..⟩
          rw [Function.update_of_ne e]
          exact h l (by simp [hl,e])
      have g := vanishes_on_keys B W side (p i) q (fun y => Z (Function.update v i y))
        hW (add v hv i) (fun hr ha => filtered v hv i hr ha) a (v i) (hv i)
      simpa only [Function.update_eq_self] using g
  exact replace Finset.univ x hx (fun i hi => (hi (Finset.mem_univ i)).elim)

#print axioms vanishes_on_tuples

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
