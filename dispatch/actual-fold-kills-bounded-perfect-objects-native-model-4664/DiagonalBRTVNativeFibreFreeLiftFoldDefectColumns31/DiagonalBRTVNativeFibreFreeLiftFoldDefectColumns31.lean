import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftPairStrict31
import HigherReconstruction.DiagonalBRTVActualKoszulKFreeFoldCross31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldHom31

/-! On the actual lifted two-slot Fold, the original cross column χ
is retained. Its four readbacks give the signed positive-two defect
of Dχ+χD, not a substitute curved differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
variable [IsDomain (P k I)] (hF : F ≠ 0)
set_option maxRecDepth 4300

local notation "W" => nativeFreeLiftStrictK31 s e hF
local notation "C" => nativeFreeLiftPlainP31 (k:=k) (I:=I) e

def nativeFreeLiftFoldCross31 : Module.End (P k I) (foldTotalCarrier31 (W)) :=
  literalKFreeFoldCross31 F (C)

theorem nativeFreeLiftFoldCross_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    nativeFreeLiftFoldCross31 s e hF (foldTotalIn31 (W) i x) = foldTotalIn31 (W) (i+1) (x.2,0) :=
  (literalKFreeFoldCross_on31 F (C) i x).trans
    (congrArg (foldTotalIn31 (W) (i+1)) (literalKFreeFoldCrossAt_read31 F (C) i x))

theorem nativeFreeLiftFold_dCross_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    foldTotalD31 (W) (nativeFreeLiftFoldCross31 s e hF (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) ((i+1)+1)
        (nativeFreeLiftD31 s e (i+1) x.2,-nativeFreeLiftT31 s e (i+1) x.2) := by
  rw [nativeFreeLiftFoldCross_on31,foldTotalD_on31]
  change foldTotalIn31 (W) ((i+1)+1) (nativeFreeLiftPairD31 s e (i+1) (x.2,0)) = _
  rw [nativeFreeLiftPairD_read31]
  apply congrArg (foldTotalIn31 (W) ((i+1)+1))
  apply Prod.ext
  · change nativeFreeLiftD31 s e (i+1) x.2 + F • 0 = _
    rw [smul_zero,add_zero]
  · change -nativeFreeLiftT31 s e (i+1) x.2 - nativeFreeLiftD31 s e ((i+1)+1) 0 = _
    rw [map_zero,sub_zero]

theorem nativeFreeLiftFold_crossD_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    nativeFreeLiftFoldCross31 s e hF (foldTotalD31 (W) (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) ((i+1)+1)
        (-nativeFreeLiftT31 s e i x.1 -nativeFreeLiftD31 s e (i+1) x.2,0) := by
  rw [foldTotalD_on31,nativeFreeLiftFoldCross_on31]
  change foldTotalIn31 (W) ((i+1)+1) ((nativeFreeLiftPairD31 s e i x).2,0) = _
  rw [nativeFreeLiftPairD_read31]

theorem nativeFreeLiftFold_hCross_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    foldTotalH31 (W) (nativeFreeLiftFoldCross31 s e hF (foldTotalIn31 (W) i x)) = foldTotalIn31 (W) i (0,x.2) :=
  literalKFreeFold_hCross_on31 F (C) i x

theorem nativeFreeLiftFold_crossH_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    nativeFreeLiftFoldCross31 s e hF (foldTotalH31 (W) (foldTotalIn31 (W) i x)) = foldTotalIn31 (W) i (x.1,0) :=
  literalKFreeFold_crossH_on31 F (C) i x

private def nativeFreeLiftFoldTPair31 (i : ℤ) : (W).base.cochain.X i →ₗ[P k I] (W).base.cochain.X ((i+1)+1) :=
  ((nativeFreeLiftT31 s e i).comp (LinearMap.fst _ _ _)).prod
    ((nativeFreeLiftT31 s e (i+1)).comp (LinearMap.snd _ _ _))

def nativeFreeLiftFoldTGrade31 : Homogeneous (W).base (W).base 2 :=
  fun i => (castComponent (W).base (show (i+1)+1 = target i 2 by rw [target_eq]; omega)).comp
    (nativeFreeLiftFoldTPair31 s e hF i)

theorem nativeFreeLiftFoldTGrade_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    foldTotalHom31 (nativeFreeLiftFoldTGrade31 s e hF) (foldTotalIn31 (W) i x) =
      foldTotalIn31 (W) ((i+1)+1) (nativeFreeLiftT31 s e i x.1,nativeFreeLiftT31 s e (i+1) x.2) := by
  rw [foldTotalHom_on31]
  let u : (i+1)+1 = target i 2 := by rw [target_eq]; omega
  exact foldTotalIn_cast31 (W) u (nativeFreeLiftT31 s e i x.1,nativeFreeLiftT31 s e (i+1) x.2)

#print axioms nativeFreeLiftFold_dCross_on31
#print axioms nativeFreeLiftFold_crossD_on31
#print axioms nativeFreeLiftFold_hCross_on31
#print axioms nativeFreeLiftFold_crossH_on31
#print axioms nativeFreeLiftFoldTGrade_on31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
