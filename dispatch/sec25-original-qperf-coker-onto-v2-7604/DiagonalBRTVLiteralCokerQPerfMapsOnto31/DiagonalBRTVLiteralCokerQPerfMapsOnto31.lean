import HigherReconstruction.DiagonalBRTVLiteralCokerConnectingIteratePostHits31
import HigherReconstruction.DiagonalBRTVLiteralCokerIteratedConnectingQPerfIso31
import HigherReconstruction.DiagonalBRTVNativeQPerfRightRoofTraceCover31
import HigherReconstruction.DiagonalBRTVNativeQPerfTraceShiftedPostClear31
import HigherReconstruction.DiagonalBRTVNativeQAcStalkMapsOnto31

/-! Surjectivity on exactly the same two original literal coherent Coker
stalks. Clear the actual right traced roof into a sufficiently high
original iterate, lift down that very iterate in qAc, then cancel its
invertible qPerf image. No fullness on arbitrary objects is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F) (a : Affine F)

include a in
theorem actualLiteralCokerQPerfMapsOnto31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (source target : Bool) :
    Function.Surjective (fun f : (actualLiteralConnectingParityCoker31 s Q source).M →ₗ[R]
      (actualLiteralConnectingParityCoker31 s T target).M =>
        (qPerf31 R).map ((qAc R).map (show object (actualLiteralConnectingParityCoker31 s Q source) ⟶
          object (actualLiteralConnectingParityCoker31 s T target) from StalkComplex.morphism f))) := by
  intro x
  let M := actualLiteralConnectingParityCoker31 s Q source
  let N := actualLiteralConnectingParityCoker31 s T target
  let A := object M
  let B := object N
  obtain ⟨Z,p,w,hp,hw⟩ := actualNativeQPerf_rightRoofTraceCover31 k (A:=A) (B:=B) x
  obtain ⟨bound,hbound⟩ := actualNativeQPerf_traceRoof_shiftedStalkPostClear31 hLift p w hp x hw
  obtain ⟨n,hn⟩ := exists_nat_gt (-bound)
  let J := actualLiteralCokerConnectingIterateNat31 s T a target n
  obtain ⟨t,_,ht⟩ := hbound (actualLiteralConnectingCokerAt31 s T target n) (n : ℤ) (by omega) J
  obtain ⟨b,hb⟩ := actualLiteralCokerConnectingIterateNat_postHits31 s Q T a hLift source target n
    ((qAc R).map w ≫ t)
  obtain ⟨f,hf⟩ := actualNativeQAcStalkMapsOnto31 M N b
  let m : A ⟶ B := StalkComplex.morphism f
  have hm : (qAc R).map m = b := hf
  have hJ : b ≫ J = (qAc R).map w ≫ t := hb
  letI : IsIso ((qPerf31 R).map J) := actualLiteralCokerConnectingIterateNat_qPerfIsIso31 s T a target n
  refine ⟨f,?_⟩
  change (qPerf31 R).map ((qAc R).map m) = x
  apply (cancel_mono ((qPerf31 R).map J)).mp
  rw [← CategoryTheory.Functor.map_comp (qPerf31 R) ((qAc R).map m) J, hm, hJ]
  exact ht.symm

#print axioms actualLiteralCokerQPerfMapsOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
