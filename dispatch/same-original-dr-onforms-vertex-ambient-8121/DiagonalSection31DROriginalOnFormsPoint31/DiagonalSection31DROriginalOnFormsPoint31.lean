import HigherReconstruction.DiagonalSection31DROriginalOnFormsPointCut31

/-! Before taking the MC subtypes, the old star on an original point
and the even Taylor ground map have the same Ω₀ coordinates. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W : ℕ}

theorem nativeOnFormsPoint_eq31 (o : Weight.Labels I) (T : Series P W)
    (x : Weight.Pos k I W 1) :
    onForms o T ((polyOps k o W).pointEquiv.symm (srcUnit x)) =
      (hochOps P W).pointEquiv.symm (tgtUnit (vertexValue T x)) := by
  let A := hochOps P W
  let y : A.Zero 0 := onForms o T ((polyOps k o W).pointEquiv.symm (srcUnit x))
  let z := tgtUnit (vertexValue T x)
  change y = A.pointEquiv.symm z
  apply A.pointEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply (tgtAxis P W).injective
  apply Subtype.ext
  funext m
  let V := Trunc P .even (W:ℤ) 1 m
  let i : piece k 0 0 →ₗ[k] Forms k 0 := (piece k 0 0).subtype
  let s : Forms k 0 →ₗ[k] k := (point k).toLinearEquiv.toLinearMap
  let p : V ⊗[k] Forms k 0 →ₗ[k] V ⊗[k] k := s.lTensor V
  let v : V := IntervalQuotient.cut P .even (W:ℤ) 1 m (vertexValue T x)
  have e : i.lTensor V ((y 0).val m) = v ⊗ₜ[k] (1 : Forms k 0) :=
    nativeOnFormsPoint_readAt31 o T x m
  have zAt : z.val m = v ⊗ₜ[k] unitForm k 0 := rfl
  have zRead : i.lTensor V (z.val m) = v ⊗ₜ[k] (1 : Forms k 0) := by
    rw [zAt, LinearMap.lTensor_tmul]
    rfl
  have scalar (w : V ⊗[k] piece k 0 0) :
      p (i.lTensor V w) = (asScalar k).toLinearMap.lTensor V w := by
    induction w with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  change ((asScalar k).toLinearMap.lTensor V) ((y 0).val m) =
    ((asScalar k).toLinearMap.lTensor V) (z.val m)
  exact (scalar ((y 0).val m)).symm.trans
    ((congrArg (fun w : V ⊗[k] Forms k 0 => p w) (e.trans zRead.symm)).trans (scalar (z.val m)))

#print axioms nativeOnFormsPoint_eq31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
