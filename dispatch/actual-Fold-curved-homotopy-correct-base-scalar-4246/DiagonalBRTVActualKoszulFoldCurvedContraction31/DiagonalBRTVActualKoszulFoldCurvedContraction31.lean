import HigherReconstruction.DiagonalBRTVActualKoszulFoldOrdinaryContraction31
import HigherReconstruction.DiagonalBRTVFoldPerturbationFinite31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldLoweringNilpotent31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityLinear31

/-! The explicit finite perturbation on the original total Fold. The
degree −2 error is precisely the sum of the two compositions of the
strict K action and the constructed native underlying homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)
variable (h : Acyclic A.base.cochain) (hp : ∀ n, Module.Projective (P k I) (A.base.cochain.X n))

theorem foldCurvedDefect_actual31 :
    foldTotalCurved31 A * foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) +
      foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) * foldTotalCurved31 A - 1 =
      foldTotalH31 A * foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) +
        foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) * foldTotalH31 A := by
  let H := foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp)
  let D := foldTotalD31 A
  let J := foldTotalH31 A
  change (D+J)*H+H*(D+J)-1=J*H+H*J
  have hd : D*H+H*D=1 := foldOrdinaryContract31 A h hp
  calc
    (D+J)*H+H*(D+J)-1 = (D*H+H*D)+(J*H+H*J)-1 := by
      rw [add_mul,mul_add]
      abel
    _ = J*H+H*J := by rw [hd]; abel

def foldCurvedLowering31 : Homogeneous A.base A.base (-2) :=
  regrade (show (-1 : ℤ)+(-1) = -2 by decide)
    (compose A.action.h (boundedAcyclicHomotopy31 A.base h hp) +
      compose (boundedAcyclicHomotopy31 A.base h hp) A.action.h)

theorem foldCurvedLowering_read31 :
    foldTotalHom31 (foldCurvedLowering31 A h hp) =
      foldTotalH31 A * foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) +
        foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) * foldTotalH31 A := by
  unfold foldCurvedLowering31
  rw [foldTotalHom_regrade31,foldTotalHom_add31,foldTotalHom_comp31,foldTotalHom_comp31,
    foldTotalHom_h31]
  rfl

include h hp in
theorem foldActualCurvedContraction31 :
    ∃ G : Module.End (P k I) (foldTotalCarrier31 A),
      foldTotalCurved31 A * G + G * foldTotalCurved31 A = 1 := by
  refine foldCurvedContraction_of_nilpotent_defect31 F (foldTotalCurved31 A)
    (foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp))
    (foldTotal_curvature31 A) ((A.base.upper-A.base.lower).toNat+1) ?_
  rw [foldCurvedDefect_actual31 A h hp, ← foldCurvedLowering_read31 A h hp]
  have he : -foldTotalHom31 (foldCurvedLowering31 A h hp) =
      foldTotalHom31 (-foldCurvedLowering31 A h hp) := by
    let W := foldCurvedLowering31 A h hp
    have hneg : (-1 : P k I) • foldTotalHom31 W = -foldTotalHom31 W := by
      apply LinearMap.ext
      intro z
      change (-1 : P k I) • (foldTotalHom31 W z) = -(foldTotalHom31 W z)
      rw [neg_one_smul]
    change -foldTotalHom31 W = foldTotalHom31 (-W)
    calc
      -foldTotalHom31 W = (-1 : P k I) • foldTotalHom31 W := hneg.symm
      _ = foldTotalHom31 ((-1 : P k I) • W) := (foldTotalHom_smul31 (-1 : P k I) W).symm
      _ = foldTotalHom31 (-W) := by rw [neg_one_smul]
  rw [he]
  exact foldTotalHom_negTwo_nilpotent31 A (-foldCurvedLowering31 A h hp)

#print axioms foldCurvedDefect_actual31
#print axioms foldCurvedLowering_read31
#print axioms foldActualCurvedContraction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
