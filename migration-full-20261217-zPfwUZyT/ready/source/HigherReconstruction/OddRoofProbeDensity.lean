import HigherReconstruction.OddRoofProbeBoth
/-! Annihilation on unit-amplitude monomial tuples suffices. Extend
first to arbitrary amplitudes, then to complete series by the actual
one-coordinate filtration estimate. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Probe
open scoped Classical
variable {n : ℕ} {p d : Fin n → ℤ} {s : Finset (Fin n)}
    {x : Fin n → LP k I} {i : Fin n} {r b : ℤ} {u v : Word k I}
open Function
variable {Z : (Fin n → LP k I) → Arrays P}

theorem scaled
    (h : ∀ x i, Linear (fun a => Z (update x i a)))
    (x : Fin n → LP k I) (hx : Z x = 0) (c : Fin n → k) :
    Z (fun i => c i • x i) = 0 := by
  let y (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then c i • x i else x i
  have hz (s : Finset (Fin n)) : Z (y s) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa [y] using hx
    | @insert i s hi ih =>
      have e : y (insert i s) = update (y s) i (c i • y s i) := by
        funext j
        by_cases eq : j=i
        · subst j; simp [y,hi]
        simp [y,eq]
      have g := (h (y s) i).smul (c i) (y s i)
      rw [e,g,update_eq_self,ih,smul_zero]
  simpa [y] using hz univ

variable [CharZero k] {T : Series P W}

def OnAtoms (T : Series P W) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (j i)) →
    raw T o (fun i => Grid.atom k (j i)) = 0

theorem Whole.atoms (h : Whole T) (a : OnAtoms T o)
    (p : Fin n → ℤ) (j : Fin n → Key I) (c : Fin n → k)
    (hp : ∀ i, Weight.deg (j i).s (j i).r = p i)
    (hj : ∀ i, 1 ≤ Weight.wt W (j i)) :
    defect T o p (fun i => Cut.keyAtom (j i) (c i)) = 0 := by
  let x : Fin n → LP k I := fun i => Cut.keyAtom (j i) (1:k)
  have hx : defect T o p x = 0 := by
    have e : typed p x = fun i => Grid.atom k (j i) := by
      funext i
      simp only [typed,Grid.atom,Grid.deg,hp,x]
    rw [defect,e]
    exact a j hj
  have e : (fun i => Cut.keyAtom (j i) (c i)) = fun i => c i • x i :=
    funext fun i => Grid.key_scale (j i) (c i)
  rw [e]
  exact scaled (fun y i => h.defect_linear o y p i) x hx c

theorem Whole.density (h : Whole T) (a : OnAtoms T o) (hW : 1 < W)
    (p : Fin n → ℤ) (x : Fin n → LP k I)
    (hx : ∀ i, x i ∈ Weight.Pos k I W (p i)) : defect T o p x = 0 :=
  Cut.vanishes_on_tuples P W .even n p (output p univ + 1) (defect T o p) hW
    (fun y _ i c e _ _ => (h.defect_linear o y p i).add c e)
    (filtered T o p) (h.atoms a p) x hx

theorem Whole.equation (h : Whole T) (a : OnAtoms T o) (hW : 1 < W) :
    T.Equation o := by
  intro n x r hx
  have e : typed (fun i => (x i).1) (fun i => (x i).2) = x := rfl
  have g := h.density a hW (fun i => (x i).1) (fun i => (x i).2)
    (fun i => letter_pos hx (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
  rw [defect,e,raw,sub_eq_zero] at g
  exact g

#print axioms scaled
#print axioms Whole.atoms
#print axioms Whole.density
#print axioms Whole.equation
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
