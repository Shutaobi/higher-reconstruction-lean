import HigherReconstruction.HHBarCharPrismMonoResidual31

/-! Exact original empty-word and endpoint formulas. No finite-jet
category or higher-arity Hochschild construction is assumed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

theorem originalPrismRestrict_empty31 (F : Family k A) (i : Bool) :
    Splice.restrict F i (1 : V k A) = ev F i [] :=
  (Splice.restrict_ev F i [] (by simp [Mono])).symm

theorem relativePrismPairResidual_empty31 (W : Odd D) (p : ℤ) (F : ℕ → Family k A)
    (i : Bool) (r : ℕ) :
    relativePrismPairResidual31 W p F i [] r = -D.d (ev (F r) i []) := by
  have hs : previous (fun s => shifted W p (F s) i []) r = 0 := by
    cases r with
    | zero => rfl
    | succ n => exact Splice.mono_shift W p (F n) i [] (by simp [Mono])
  simp [relativePrismPairResidual31, inside, front, back, hs]

/-- The endpoint part on the old singleton i → j. Here p is the
suspended degree of the arity-zero value and q is the unsuspended arrow degree. -/
theorem originalPrismArityZero_endpointSigns31 (p q : ℤ) (F : Family k A) (i j : Bool)
    (a : L k A) (ha : Grade g (q - 1) a) (hj : Grade g p (ev F j [])) :
    koszulSign k (p + 1) • front D p F [(a, i)] - back D F j [(a, i)] =
      koszulSign k (p + 1) •
        (koszulSign k ((p + 1) * q) • D.mul a (ev F i []) - D.mul (ev F j []) a) := by
  change koszulSign k (p + 1) • D.mul (θ g (p + 1) a) (ev F i []) -
    D.mul (θ g 1 (ev F j [])) a = _
  rw [theta_grade _ ha, sub_add_cancel, theta_grade _ hj, one_mul]
  simp only [map_smul, LinearMap.smul_apply, smul_sub]

#print axioms originalPrismRestrict_empty31
#print axioms relativePrismPairResidual_empty31
#print axioms originalPrismArityZero_endpointSigns31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
