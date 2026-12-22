import HigherReconstruction.DiagonalNormalAtomicStep
import HigherReconstruction.OddRoofFinite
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

/-- A filtered additive map to the full algebraic array coefficients is
detected by single keys. The proof removes *one finite weight at a time*
and uses separation of the target; it does not assume termwise action
on an infinite support. The output degree and parity are arbitrary. -/
theorem vanishes_on_keys (side : Side) (p q : ℤ) (T : Poly k I → Arrays B) (hW : 1 < W)
    (add : ∀ x y : Poly k I, x ∈ Weight.space k I W p 1 → y ∈ Weight.space k I W p 1 →
      T (x+y) = T x + T y)
    (filtered : ∀ {r : ℤ} {x : Poly k I}, 1≤r → x ∈ Weight.space k I W p r →
      T x ∈ tail B side W r q)
    (atoms : ∀ (j : Weight.Key I) (t : k), Weight.deg j.s j.r = p →
      1 ≤ Weight.wt W j → T (keyAtom j t) = 0)
    (x : Poly k I) (hx : x ∈ Weight.space k I W p 1) : T x = 0 := by
  have hz : T 0 = 0 := by
    have h := add 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    apply add_left_cancel (a:=T 0)
    rw [← h,add_zero,add_zero]
  have zero (r : ℤ) (hr : 1 ≤ r) (y : Poly k I) (s : Finset (KeysAt I W p r)) :
      T (∑ i ∈ s, splitAtom W y i) = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,hz]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add _ _ (Weight.space_mono hr (splitAtom_mem W i))
        (Weight.space_mono hr (splitAtom_finite W s)),ih,add_zero,splitAtom]
      exact atoms _ _ i.property.1 (hr.trans (le_of_eq (Eq.symm i.property.2)))
  have gain (m : ℕ) (r : ℤ) (hr : 1 ≤ r) (y : Poly k I) (hy : y ∈ Weight.space k I W p r) :
      T y ∈ tail B side W (r + (m:ℤ)) q := by
    induction m generalizing r y with
    | zero => rw [Nat.cast_zero,add_zero]; exact filtered hr hy
    | succ m ih =>
      letI : Finite (KeysAt I W p r) := Weight.finite_keys hW
      letI : Fintype (KeysAt I W p r) := Fintype.ofFinite _
      let a := ∑ i : KeysAt I W p r, splitAtom W y i
      have ha : a ∈ Weight.space k I W p 1 := Weight.space_mono hr (splitAtom_finite W _)
      have ht : y-a ∈ Weight.space k I W p (r+1) := splitAtom_step W hy
      have e : T y = T (y-a) := by
        have u := add (y-a) a (Weight.space_mono (by omega) ht) ha
        have z : T a = 0 := zero r hr y Finset.univ
        rwa [sub_add_cancel,z,add_zero] at u
      rw [e,show r+((m+1:ℕ):ℤ) = (r+1)+(m:ℤ) by omega]
      exact ih (r+1) (by omega) (y-a) ht
  apply HigherReconstruction.OddRoof.Taylor.Prism.separated B (j:=side) (M:=W) (p:=q)
  intro m
  rw [add_comm]
  exact gain m 1 le_rfl x hx

#print axioms vanishes_on_keys

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
