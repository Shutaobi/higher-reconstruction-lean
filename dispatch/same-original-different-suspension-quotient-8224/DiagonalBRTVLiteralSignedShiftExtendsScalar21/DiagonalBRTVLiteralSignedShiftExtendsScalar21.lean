import HigherReconstruction.DiagonalBRTVLiteralBoundarySignedIncl21
import HigherReconstruction.DiagonalBRTVOriginalLiteralFreeLineKernel31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVLiteralFreeLineCoker31

/-! Extension to the actual scalar R across the original signed
inclusion j_Q. Use the same free-line Coker R, the exact lift to
its closed literal matrix and the same odd boundary factor. No
relative injectivity, Extends hypothesis, or changed j_Q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_extendsScalar21
    (hnz : Function.Injective (fun x : P k I => F*x))
    (v : (s.entryCok Q.down).M →ₗ[R] R) :
    ∃ d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] R,
      d.comp (literalShiftInclR31 s Q.down) = v := by
  let e := freeLineEntryIso31 s
  obtain ⟨a,ha⟩ :=
    originalLiteralCoker_lift31 (Q:=Q) (T:=freeLineLabel31 F) s hnz (e.symm.toLinearMap.comp v)
  obtain ⟨w,hw⟩ :=
    originalLiteralCoker_factorFreeLine_boundary31 s a hnz v e.symm.toLinearMap ha
  have hA : literalBoundaryCycle31 (algebraMap k (P k I)) w = a := Subtype.ext hw
  let b := literalBoundarySignedFreeLeg21 s w
  have hb : b.comp (literalShiftInclR31 s Q.down) = e.symm.toLinearMap.comp v := by
    change (literalBoundarySignedFreeLeg21 s w).comp (literalShiftInclR31 s Q.down) = _
    rw [← literalBoundary_factorsThroughSignedIncl21 s w, hA]
    exact ha
  refine ⟨e.toLinearMap.comp b,LinearMap.ext fun x => ?_⟩
  have hx : b (literalShiftInclR31 s Q.down x) = e.symm (v x) := LinearMap.congr_fun hb x
  change e (b (literalShiftInclR31 s Q.down x)) = v x
  exact (congrArg (fun z => e z) hx).trans (e.apply_symm_apply (v x))

#print axioms literalSignedShift_extendsScalar21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
