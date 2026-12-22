import HigherReconstruction.DiagonalBRTVLiteralConeRPushoutMaps31

/-! The very same original R-linear cone inclusion is injective
because its unchanged underlying map is the checked signed
ambient Coker inclusion. This is independent of every
connecting-class and positive-projection comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)

theorem literalConeCokerInclR_injective_of_regular31
    (hf : Function.Injective (fun a : P k I => F*a)) :
    Function.Injective (literalConeCokerInclR31 s Q T h hg) :=
  Factor.literalConeCokerIncl_injective31 Q T h hg hf

#print axioms literalConeCokerInclR_injective_of_regular31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
