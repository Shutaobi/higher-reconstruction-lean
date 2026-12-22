import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceBounded31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutAug31

/-! Both the brutal and the capped complexes augment to the very same
original Coker C_0. In the capped n=0 case the one boundary is the
original Coker inclusion, not a formal second periodic differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower SYStalk
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

theorem actualLiteralFreeSourceAug_interior_zero31
    (x : ((actualLiteralFreeSourceRows31 s Q a initial).term 1).M) :
    actualLiteralFreeSliceProj31 s Q initial 0 ((actualLiteralFreeSourceRows31 s Q a initial).d 0 x) = 0 :=
  (actualLiteralFreeSliceAug_exact31 s Q initial _).mpr ⟨x, rfl⟩

theorem actualLiteralFreeSourceAug_cap_zero31
    (e : (0 : ℕ) = n) (x : (actualLiteralFreeSourceCap31 s Q a initial n).extra.M) :
    actualLiteralFreeSliceProj31 s Q initial 0
      (actualNativeNegativeCohCast31
        (congrArg (actualLiteralFreeSourceRows31 s Q a initial).term e).symm
        ((actualLiteralFreeSourceCap31 s Q a initial n).into x)) = 0 := by
  subst n
  change actualLiteralFreeSliceProj31 s Q initial 0 (actualLiteralFreeSliceCap31 s Q initial 0 x) = 0
  exact (actualLiteralFreeSliceCap_exact31 s Q initial 0 _).mpr ⟨x, rfl⟩

def actualLiteralFreeSourceBrutalAug31 :
    Chain (actualLiteralFreeSourceBrutal31 s Q a initial n).cochain
      (StalkComplex.single (actualLiteralConnectingCokerAt31 s Q initial 0)) :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeNegativeNatCutAug31 T n (actualNativeNegativeNatZeroCap31 T n)
    (actualLiteralConnectingCokerAt31 s Q initial 0) (actualLiteralFreeSliceProj31 s Q initial 0)
    (actualLiteralFreeSourceAug_interior_zero31 s Q a initial)
    (by intro _ _; simp only [actualNativeNegativeNatZeroCap31, LinearMap.zero_apply, map_zero])

def actualLiteralFreeSourceCappedAug31 :
    Chain (actualLiteralFreeSourceCapped31 s Q a initial n).cochain
      (StalkComplex.single (actualLiteralConnectingCokerAt31 s Q initial 0)) :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeNegativeNatCutAug31 T n (actualLiteralFreeSourceCap31 s Q a initial n)
    (actualLiteralConnectingCokerAt31 s Q initial 0) (actualLiteralFreeSliceProj31 s Q initial 0)
    (actualLiteralFreeSourceAug_interior_zero31 s Q a initial)
    (actualLiteralFreeSourceAug_cap_zero31 s Q a initial n)

#print axioms actualLiteralFreeSourceAug_interior_zero31
#print axioms actualLiteralFreeSourceAug_cap_zero31
#print axioms actualLiteralFreeSourceBrutalAug31
#print axioms actualLiteralFreeSourceCappedAug31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
