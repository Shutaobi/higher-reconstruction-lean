import HigherReconstruction.HHBarCharPath

/-!
An explicit relative k[t]-linear Hochschild cocycle. There need not
be any one bound for the polynomial degrees at all arities. At an
individual input the output is a polynomial. The restrictions are
given in the pre-existing coderivation coordinates and must agree
on **all** monochromatic paths, not just the empty tensor.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}


def previous {M : Type*} [Zero M] (f : ℕ → M) : ℕ → M
  | 0 => 0
  | n+1 => f n

def shifted (W : Odd D) (p : ℤ) (F : Family k A) (i : Bool) (w : Path k A) :=
  W.shear i (stop i w) (ev F i w) -
    koszulSign k (p+1) • inside W true i (ev F i) w

def Mono (i : Bool) (w : Path k A) := ∀ a ∈ w, a.2 = i

structure Relative (W : Odd D) (p : ℤ) where
  co : ℕ → Family k A
  grade : ∀ (r : ℕ) (i : Bool) (js : List Bool) {q} {v : V k A},
    v ∈ Homogeneous k g q → Grade g (q+p) (co r i js v)
  finite : ∀ i w, ∃ N, ∀ r ≥ N, ev (co r) i w = 0
  restriction : Bool → ℕ → D.bar.cycles p
  agrees : ∀ i r w, Mono i w → ev (co r) i w = symbol (restriction i r) (tensor w)
  cocycle : ∀ i w r,
    D.d (ev (co r) i w) =
      koszulSign k (p+1) • inside W false i (ev (co r) i) w +
      koszulSign k (p+1) • front D p (co r) w - back D (co r) i w -
      previous (fun s => shifted W p (co s) i w) r

variable {W : Odd D} (z : Relative W p)

/-- Extension of a *class*, not a prescribed representative. -/
def Extends (x : D.bar.HH p) : Prop :=
  ∀ r, D.bar.cls p (z.restriction false r) = if r = 0 then x else 0

def output (i : Bool) (r : ℕ) := D.bar.chi p (D.bar.cls p (z.restriction i r))

theorem output_value (i : Bool) (r : ℕ) :
    (D.bar.empty p (z.restriction i r)).val = letter (ev (z.co r) i []) := by
  have f : Form g p (z.restriction i r).val := (z.restriction i r).property.1
  rw [z.agrees i r [] (by simp [Mono])]
  exact f.empty.symm

theorem output_finite (i : Bool) : ∃ N, ∀ r ≥ N, output z i r = 0 := by
  obtain ⟨N,h⟩ := z.finite i []
  refine ⟨N,fun r hr => ?_⟩
  have e : D.bar.empty p (z.restriction i r) = 0 :=
    Subtype.ext (by rw [output_value,h r hr,map_zero]; rfl)
  rw [output,AlgebraBar.chi_mk,e,map_zero]

#print axioms output_finite
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
