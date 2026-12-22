import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVNativeTermwiseSES31

/-! The actual quotient chain map of a true termwise exact strict K
sequence is itself K-linear on the original Koszul cone. Its underlying
quasi-isomorphism is the already verified ordinary SES augmentation.
The cone's diagonal ε-accounting is retained. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {K E M : KoszulBounded31 F}
variable {j : K ⟶ E} {p : E ⟶ M} (h : NativeTermwiseSES31 j.val p.val)

def actualKoszulSESQuotient31 : nativeKoszulCone31 j ⟶ M :=
  ⟨nativeTermwiseSESConeAug31 h,by
    intro i x
    change p.val.app (target i (-1)) (E.action.h i x.1) =
      M.action.h i (p.val.app i x.1)
    exact p.property i x.1⟩

theorem actualKoszulSESQuotient_read31 (i : ℤ) (y : E.base.cochain.X i) (x : K.base.cochain.X (i+1)) :
    (actualKoszulSESQuotient31 h).val.app i (y,x) = p.val.app i y := rfl

theorem actualKoszulSESQuotient_quasi31 : quasi31 F (actualKoszulSESQuotient31 h) :=
  nativeTermwiseSESConeAug_quasi31 h

#print axioms actualKoszulSESQuotient31
#print axioms actualKoszulSESQuotient_read31
#print axioms actualKoszulSESQuotient_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
