import HigherReconstruction.DiagonalBRTVLiteralCartierCoefficientDGA31
import HigherReconstruction.DiagonalBRTVLiteralCartierFreeLineCoefficients31
import HigherReconstruction.DiagonalBRTVLiteralKoszulFreeLineQ31

/-! The multiplication on the coordinate coefficient K(P,F) reads
the very same fixed π in degree zero of the original strict free
line augmentation. The odd coefficient dies exactly, and the
original quasi-isomorphism is the one already checked in 1667. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "Q" => Z2.freeLineLabel31 F

theorem actualCartierFreeLineAug_even31 (x : (literalKoszulComplex31 Q).cochain.X 0) :
    s.freeLineEntryMap31 ((literalKoszulAugChain31 s Q).app 0 x) =
      actualCartierCoeffAug31 s (TrivSqZeroExt.inl (actualCartierNativeEvenCoeff31 F x)) := by
  rw [literalKoszulAugChain_zero31,freeLineEntryMap_mk31]
  rfl

theorem actualCartierFreeLineAug_odd31 (x : (literalKoszulComplex31 Q).cochain.X (-1)) :
    (literalKoszulAugChain31 s Q).app (-1) x = 0 :=
  literalKoszulAugMap_other31 s Q (-1) (by decide) x

omit [Fintype I] in
theorem actualCartierCoeffAug_isMultiplicative31 (x y : actualCartierCoeff31 k I) :
    actualCartierCoeffAug31 s (x*y) = actualCartierCoeffAug31 s x * actualCartierCoeffAug31 s y :=
  map_mul (actualCartierCoeffAug31 s) x y

#print axioms actualCartierFreeLineAug_even31
#print axioms actualCartierFreeLineAug_odd31
#print axioms actualCartierCoeffAug_isMultiplicative31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
