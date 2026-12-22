import HigherReconstruction.DiagonalKnorrerPrintedTensorCokerGauge21
import HigherReconstruction.DiagonalKnorrerStep
import HigherReconstruction.DiagonalBRTVEntryCok

/-! For the one actual hyperbolic extension, descend the identified
odd-block quotients through the very same Fibre. No replacement module,
projective summand, geometric equivalence, or new choice of chart enters. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I}

abbrev literalSignedKnorrerTensor21 (Q : Z2.Factor (P k I) F) :
    Z2.Factor (P k (Plus I)) (add F) :=
  Z2.Knorrer.tensor (inclusion k I) (pair (k:=k) (I:=I) false) (pair (k:=k) (I:=I) true) Q

abbrev literalPublishedKnorrerTensor21 (Q : Z2.Factor (P k I) F) :
    Z2.Factor (P k (Plus I)) (add F) :=
  Z2.Knorrer.printedTensorFactor21 (inclusion k I)
    (pair (k:=k) (I:=I) false) (pair (k:=k) (I:=I) true) Q

def literalPublishedKnorrerSameEntryCok21 (s : Fibre k R (add F))
    (Q : Z2.Factor (P k I) F) :
    (s.entryCok (literalSignedKnorrerTensor21 Q)).M ≃ₗ[R]
      (s.entryCok (literalPublishedKnorrerTensor21 Q)).M :=
  let e := Z2.Knorrer.printedTensorCokerEquiv21 (inclusion k I)
    (pair (k:=k) (I:=I) false) (pair (k:=k) (I:=I) true) Q
  LinearEquiv.ofBijective (s.descendMap
    (literalSignedKnorrerTensor21 Q).killed (literalPublishedKnorrerTensor21 Q).killed
    e.toLinearMap) e.bijective

theorem literalPublishedKnorrerSameEntryCok_mkQ21 (s : Fibre k R (add F))
    (Q : Z2.Factor (P k I) F)
    (x : ↥((literalSignedKnorrerTensor21 Q).size.part (P k (Plus I)) 0)) :
    literalPublishedKnorrerSameEntryCok21 s Q
      ((LinearMap.range (literalSignedKnorrerTensor21 Q).d₁).mkQ x) =
    (LinearMap.range (literalPublishedKnorrerTensor21 Q).d₁).mkQ x :=
  Z2.Knorrer.printedTensorCokerEquiv_mkQ21 (inclusion k I)
    (pair (k:=k) (I:=I) false) (pair (k:=k) (I:=I) true) Q x

#print axioms literalPublishedKnorrerSameEntryCok21
#print axioms literalPublishedKnorrerSameEntryCok_mkQ21

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
end
