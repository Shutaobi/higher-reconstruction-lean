import HigherReconstruction.DiagonalBRTVLiteralShiftCokSignZero21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerFreeLeg21
import HigherReconstruction.DiagonalBRTVLiteralConeCokerRInclusionExact31

/-! The actual short exact Coker row of the same standard cone.
The first arrow is the original Test inclusion, the second the
original positive closed projection. Neither the stable triangle
nor an arbitrary cone comparison is a hypothesis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedExactRowTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedExactRowTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_kernelPositiveR21 (a : (ℒ).ZMap Q T 0) :
    Function.Exact
      (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)) := by
  intro z
  let h := literalClosedMatrix_mem21 φ₀ a
  let hg := literalClosedMatrix_comm21 φ₀ a
  let e := s.literalSuspendCokerR31 Q.down
  let p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  have hread : e (p z) =
      Factor.literalShiftCokRemoveSign31 Q.down
        (Factor.literalConeCokerProj31 Q.down T.down h hg z) :=
    literalStandardClosedPositive_onCokerR21 s a z
  have hi := (literalStandardClosedCoker_legsR21 s a).2
  calc
    p z = 0 ↔ e (p z) = 0 :=
      ⟨fun hz => (congrArg (fun w => e w) hz).trans (map_zero e),
        fun hz => e.injective (hz.trans (map_zero e).symm)⟩
    _ ↔ Factor.literalConeCokerProj31 Q.down T.down h hg z = 0 := by
      rw [hread]
      exact Factor.literalShiftCokRemoveSign_eqZero21 Q.down _
    _ ↔ ∃ w, Factor.literalConeCokerIncl31 Q.down T.down h hg w = z :=
      Factor.literalConeCoker_middleExact31 Q.down T.down h hg z
    _ ↔ ∃ w, s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i w = z :=
      ⟨fun ⟨w,hw⟩ => ⟨w,(LinearMap.congr_fun hi w).trans hw⟩,
        fun ⟨w,hw⟩ => ⟨w,(LinearMap.congr_fun hi w).symm.trans hw⟩⟩

theorem literalStandardClosedCoker_shortExactR21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x)) :
    Function.Injective (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i) ∧
    Function.Surjective (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)) ∧
    Function.Exact (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)) := by
  let h := literalClosedMatrix_mem21 φ₀ a
  let hg := literalClosedMatrix_comm21 φ₀ a
  refine ⟨?_,?_,literalStandardClosedCoker_kernelPositiveR21 s a⟩
  · have hi := (literalStandardClosedCoker_legsR21 s a).2
    intro x y hxy
    apply literalConeCokerInclR_injective_of_regular31 s Q.down T.down h hg hnz
    exact (LinearMap.congr_fun hi x).symm.trans (hxy.trans (LinearMap.congr_fun hi y))
  · intro y
    obtain ⟨z,hz⟩ := literalSignedShiftQuotientR_surjective21 s Q.down y
    exact ⟨literalStandardClosedCokerBottomR21 s a z,
      (literalStandardClosedPositive_onFreeLegR21 s a z).trans hz⟩

#print axioms literalStandardClosedCoker_kernelPositiveR21
#print axioms literalStandardClosedCoker_shortExactR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
