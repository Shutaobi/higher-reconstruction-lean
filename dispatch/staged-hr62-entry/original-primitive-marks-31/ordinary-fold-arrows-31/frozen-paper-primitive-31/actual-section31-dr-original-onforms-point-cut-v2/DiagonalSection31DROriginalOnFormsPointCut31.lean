import HigherReconstruction.HRFormsShared
import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsZeroCompare

/-! The actual finite cut of the same Taylor map's Ω₀ row, after the
original inclusion of scalar forms. No curvature condition is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W : ℕ}

omit [CharZero k] in
theorem nativeTransportPoint_zero31 (o : Weight.Labels I)
    (x : Weight.Pos k I W 1) :
    transport k o W 0 ((polyOps k o W).pointEquiv.symm (srcUnit x)) 0 = unitInput 0 x := by
  rfl

theorem nativeOnFormsPoint_readAt31 (o : Weight.Labels I) (T : Series P W)
    (x : Weight.Pos k I W 1) (m : ℕ) :
    ((hochOps P W).read
      (onForms o T ((polyOps k o W).pointEquiv.symm (srcUnit x))) 0).val m =
      IntervalQuotient.cut P .even (W:ℤ) 1 m (vertexValue T x) ⊗ₜ[k] (1 : Forms k 0) := by
  let X : (polyOps k o W).Zero 0 := (polyOps k o W).pointEquiv.symm (srcUnit x)
  have hX : transport k o W 0 X 0 = unitInput 0 x := nativeTransportPoint_zero31 o x
  calc
    _ = (pointForm T 0 (transport k o W 0 X)).val m :=
      congrArg (fun y : (hochOps P W).Gr 1 0 => y.val m) (onForms_read o T X 0)
    _ = _ := pointForm_zero T (transport k o W 0 X) x hX m

#print axioms nativeTransportPoint_zero31
#print axioms nativeOnFormsPoint_readAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
