import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftFoldDefectColumns31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldRaisingNilpotent31
import HigherReconstruction.DiagonalBRTVFoldPerturbationFinite31
import Mathlib.Tactic.Abel

/-! The true Fold defect of the original χ is minus the positive-two
T-column. A finite nilpotent correction gives a genuine contraction of
the actual bounded projective lift of the finite free R complex. -/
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

theorem nativeFreeLiftFoldCross_defect31 :
    foldTotalCurved31 (W) * nativeFreeLiftFoldCross31 s e hF +
      nativeFreeLiftFoldCross31 s e hF * foldTotalCurved31 (W) =
      1 - foldTotalHom31 (nativeFreeLiftFoldTGrade31 s e hF) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change (foldTotalD31 (W)+foldTotalH31 (W))
      (nativeFreeLiftFoldCross31 s e hF (foldTotalIn31 (W) i x)) +
    nativeFreeLiftFoldCross31 s e hF ((foldTotalD31 (W)+foldTotalH31 (W)) (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) i x - foldTotalHom31 (nativeFreeLiftFoldTGrade31 s e hF) (foldTotalIn31 (W) i x)
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add,nativeFreeLiftFold_dCross_on31,
    nativeFreeLiftFold_hCross_on31,nativeFreeLiftFold_crossD_on31,nativeFreeLiftFold_crossH_on31,
    nativeFreeLiftFoldTGrade_on31]
  let U := foldTotalIn31 (W) ((i+1)+1)
  let V := foldTotalIn31 (W) i
  let y := (nativeFreeLiftT31 s e i x.1,nativeFreeLiftT31 s e (i+1) x.2)
  have hraise : U (nativeFreeLiftD31 s e (i+1) x.2,-nativeFreeLiftT31 s e (i+1) x.2) +
      U (-nativeFreeLiftT31 s e i x.1 -nativeFreeLiftD31 s e (i+1) x.2,0) = -U y := by
    rw [← U.map_add,← U.map_neg y]
    apply congrArg U
    apply Prod.ext
    · change nativeFreeLiftD31 s e (i+1) x.2 +
        (-nativeFreeLiftT31 s e i x.1 -nativeFreeLiftD31 s e (i+1) x.2) = -nativeFreeLiftT31 s e i x.1
      abel
    · exact add_zero _
  have hstay : V (0,x.2) + V (x.1,0) = V x := by
    rw [← map_add]
    exact congrArg V (Prod.ext (zero_add x.1) (add_zero x.2))
  change (U (nativeFreeLiftD31 s e (i+1) x.2,-nativeFreeLiftT31 s e (i+1) x.2) + V (0,x.2)) +
    (U (-nativeFreeLiftT31 s e i x.1 -nativeFreeLiftD31 s e (i+1) x.2,0) + V (x.1,0)) = V x - U y
  rw [add_add_add_comm,hraise,hstay]
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

theorem nativeFreeLiftFold_contract31 :
    ∃ G : Module.End (P k I) (foldTotalCarrier31 (W)),
      foldTotalCurved31 (W) * G + G * foldTotalCurved31 (W) = 1 := by
  let D := foldTotalCurved31 (W)
  let H := nativeFreeLiftFoldCross31 s e hF
  let m := ((W).base.upper-(W).base.lower).toNat+1
  have hD : D * D = F • (1 : Module.End (P k I) (foldTotalCarrier31 (W))) :=
    foldTotal_curvature31 (W)
  have hsign : -(D*H+H*D-1) = foldTotalHom31 (nativeFreeLiftFoldTGrade31 s e hF) := by
    change -(foldTotalCurved31 (W)*nativeFreeLiftFoldCross31 s e hF +
      nativeFreeLiftFoldCross31 s e hF*foldTotalCurved31 (W)-1) = _
    rw [nativeFreeLiftFoldCross_defect31]
    abel
  apply foldCurvedContraction_of_nilpotent_defect31 F D H hD m
  rw [hsign]
  exact foldTotalHom_posTwo_nilpotent31 (W) (nativeFreeLiftFoldTGrade31 s e hF)

#print axioms nativeFreeLiftFoldCross_defect31
#print axioms nativeFreeLiftFold_contract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
