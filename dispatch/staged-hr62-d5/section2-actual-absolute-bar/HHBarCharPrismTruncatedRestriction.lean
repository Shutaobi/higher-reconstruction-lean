import HigherReconstruction.HHBarCharPolyRestriction

/-! Truncate the original colored relative cochain coefficientwise.
The cocycle recurrence is asserted only strictly below the cutoff, and
the monochrome read is the same original `restrictZ` on those coefficients. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}
  {W : Odd D} {p : ℤ} (z : Relative W p)

def cutRelativeCoefficients (N r : ℕ) : Family k A :=
  if r < N then z.co r else 0

theorem cutRelativeCoefficients_previous_shift (N r : ℕ) (i : Bool) (w : Path k A)
    (hr : r < N) :
    previous (fun s => shifted W p (cutRelativeCoefficients z N s) i w) r =
      previous (fun s => shifted W p (z.co s) i w) r := by
  cases r with
  | zero => rfl
  | succ r =>
      have hs : r < N := Nat.lt_trans (Nat.lt_succ_self r) hr
      simp only [previous, cutRelativeCoefficients, if_pos hs]

theorem cutRelativeCoefficients_cocycle (N r : ℕ) (i : Bool) (w : Path k A)
    (hr : r < N) :
    D.d (ev (cutRelativeCoefficients z N r) i w) =
      koszulSign k (p+1) • inside W false i (ev (cutRelativeCoefficients z N r) i) w +
      koszulSign k (p+1) • front D p (cutRelativeCoefficients z N r) w -
      back D (cutRelativeCoefficients z N r) i w -
      previous (fun s => shifted W p (cutRelativeCoefficients z N s) i w) r := by
  have hcut : cutRelativeCoefficients z N r = z.co r := if_pos hr
  rw [hcut, cutRelativeCoefficients_previous_shift z N r i w hr]
  exact z.cocycle i w r

theorem cutRelativeCoefficients_restrictZ (N : ℕ) (r : Fin N) (i : Bool)
    (w : Path k A) (hw : Mono i w) :
    ev (cutRelativeCoefficients z N r.val) i w =
      symbol ((restrictZ z i).z r.val) (tensor w) := by
  change ev (cutRelativeCoefficients z N r.val) i w = symbol (z.restriction i r.val) (tensor w)
  have hcut : cutRelativeCoefficients z N r.val = z.co r.val := if_pos r.isLt
  rw [hcut]
  exact z.agrees i r.val w hw

#print axioms cutRelativeCoefficients_previous_shift
#print axioms cutRelativeCoefficients_cocycle
#print axioms cutRelativeCoefficients_restrictZ
end HigherReconstruction.Characteristic.DiagonalBar.Prism
