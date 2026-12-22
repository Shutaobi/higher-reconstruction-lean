import HigherReconstruction.HHBarCharSpliceMonoEnds

/-! The actual two-object signed residual on a monochromatic path is
the original one-object Hochschild defect. The shifted coefficient
vanishes on monochromatic paths before any specialization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

def relativePrismPairResidual31 (W : Odd D) (p : ℤ) (F : ℕ → Family k A)
    (i : Bool) (w : Path k A) (r : ℕ) : L k A :=
  koszulSign k (p + 1) • inside W false i (ev (F r) i) w +
    koszulSign k (p + 1) • front D p (F r) w - back D (F r) i w -
      previous (fun s => shifted W p (F s) i w) r - D.d (ev (F r) i w)

theorem relativePrismPairResidual_mono31 (W : Odd D) (p : ℤ) (F : ℕ → Family k A)
    (i : Bool) (w : Path k A) (r : ℕ) (hw : Mono i w) :
    relativePrismPairResidual31 W p F i w r =
      Ordered.defect D p (Splice.restrict (F r) i) (tensor w) := by
  have ht : previous (fun s => shifted W p (F s) i w) r = 0 := by
    cases r with
    | zero => rfl
    | succ n => exact Splice.mono_shift W p (F n) i w hw
  rw [relativePrismPairResidual31, ht, sub_zero, Splice.mono_front D p (F r) i w hw,
    Splice.mono_back D (F r) i w hw,
    Splice.monochrome_inside W false i w hw (ev (F r) i) (Splice.restrict (F r) i)
      (Splice.restrict_ev (F r) i),
    if_neg (by decide), Splice.restrict_ev (F r) i w hw, Ordered.defect_val]

#print axioms relativePrismPairResidual_mono31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
