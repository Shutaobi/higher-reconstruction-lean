import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneCokernelInjective31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeFiniteAmbientSupport31

/-! Only the existing good bottom at the zero-length ambient corner:
the same quotient projection cannot create a nonzero element from
a subsingleton degree-one term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomDegreeOneCokernel_subsingleton31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (h : Subsingleton ((actualFibreQuotientHomCochain31 s J).X (0+1))) :
    Subsingleton (actualFibreQuotientHomDegreeOneCokernel31 s J) := by
  let E := actualFibreQuotientHomCochain31 s J
  let U := LinearMap.range (E.d 0)
  letI : Subsingleton (E.X (0+1)) := h
  constructor
  intro y z
  obtain ⟨x, hx⟩ := U.mkQ_surjective y
  obtain ⟨w, hw⟩ := U.mkQ_surjective z
  exact hx.symm.trans ((congrArg U.mkQ (Subsingleton.elim x w)).trans hw)

theorem actualFibreQuotientHomFiniteAmbient_goodBottom_of_card_zero31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (hcard : Fintype.card I = 0) :
    Subsingleton (actualFibreQuotientHomDegreeOneCokernel31 s (actualAmbientFiniteSelfInjectiveCochain31 a)) :=
  actualFibreQuotientHomDegreeOneCokernel_subsingleton31 s (actualAmbientFiniteSelfInjectiveCochain31 a)
    (actualFibreQuotientHomFiniteAmbient_one_of_card_zero31 s a hcard)

#print axioms actualFibreQuotientHomDegreeOneCokernel_subsingleton31
#print axioms actualFibreQuotientHomFiniteAmbient_goodBottom_of_card_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
