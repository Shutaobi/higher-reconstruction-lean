import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceAug31
import HigherReconstruction.DiagonalBRTVNativeCochainUpperCutStalkComm31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutUpperAugRead31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! The same raw map on the retained projective terms extends over the
literal Coker cap, since the target is zero through the splice.
Its composition with the original stalk map is the capped augmentation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

def actualLiteralFreeSourceCappedExtend31 {U : BoundedCoh R} (hn : -(n : ℤ) < U.lower)
    (f : actualLiteralFreeSourceBrutal31 s Q a initial n ⟶ U) :
    actualLiteralFreeSourceCapped31 s Q a initial n ⟶ U :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeCochainUpperCutExtend31
    (actualNativeNegativeNatCutUpperCompare31 T n (actualLiteralFreeSourceCap31 s Q a initial n)
      (actualNativeNegativeNatZeroCap31 T n)) f
    (fun i hi => U.outside i (Or.inl (lt_of_le_of_lt hi hn)))

theorem actualLiteralFreeSourceCappedExtend_aug31 {U : BoundedCoh R}
    (hn : -(n : ℤ) < U.lower) (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0))
    (f : actualLiteralFreeSourceBrutal31 s Q a initial n ⟶ U)
    (hf : f ≫ p = (show actualLiteralFreeSourceBrutal31 s Q a initial n ⟶
      object (actualLiteralConnectingCokerAt31 s Q initial 0) from actualLiteralFreeSourceBrutalAug31 s Q a initial n)) :
    actualLiteralFreeSourceCappedExtend31 s Q a initial n hn f ≫ p =
      (show actualLiteralFreeSourceCapped31 s Q a initial n ⟶
        object (actualLiteralConnectingCokerAt31 s Q initial 0) from actualLiteralFreeSourceCappedAug31 s Q a initial n) := by
  let T := actualLiteralFreeSourceRows31 s Q a initial
  let C₁ := actualLiteralFreeSourceCap31 s Q a initial n
  let C₂ := actualNativeNegativeNatZeroCap31 T n
  let M := actualLiteralConnectingCokerAt31 s Q initial 0
  let b := actualLiteralFreeSliceProj31 s Q initial 0
  have h₂ (e : (0 : ℕ) = n) (x : C₂.extra.M) :
      b (actualNativeNegativeCohCast31 (congrArg T.term e).symm (C₂.into x)) = 0 := by
    simp only [C₂, actualNativeNegativeNatZeroCap31, LinearMap.zero_apply, map_zero]
  exact actualNativeCochainUpperCutExtend_stalkComm31 M
    (actualNativeNegativeNatCutUpperCompare31 T n C₁ C₂) f p
    (actualLiteralFreeSourceCappedAug31 s Q a initial n) (actualLiteralFreeSourceBrutalAug31 s Q a initial n)
    (fun i hi => U.outside i (Or.inl (lt_of_le_of_lt hi hn))) (by omega) hf
    (actualNativeNegativeNatCutAug_upperRead31 T n C₁ C₂ M b
      (actualLiteralFreeSourceAug_interior_zero31 s Q a initial)
      (actualLiteralFreeSourceAug_cap_zero31 s Q a initial n) h₂)

#print axioms actualLiteralFreeSourceCappedExtend31
#print axioms actualLiteralFreeSourceCappedExtend_aug31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
