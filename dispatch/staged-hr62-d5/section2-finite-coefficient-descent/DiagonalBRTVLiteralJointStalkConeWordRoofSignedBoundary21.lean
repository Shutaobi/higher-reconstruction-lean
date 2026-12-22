import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeWordRoof21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeSignedSourceProjection21

/-! The actual signed endpoint square of the native Word roof holds
up to an explicit degree minus one boundary. The boundary is the
negative of the original cone's B-primitive followed by the original
negative source projection. This is on the same three literal cones. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh BoundedQuotient SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem jointDgRoof00_21 : (0:ℤ)+0=0 := by decide
private theorem jointDgRoofM0_21 : (-1:ℤ)+0=-1 := by decide

private theorem jointDgRoof_postBoundary21 (k : Type u) [Field k] [Algebra k R]
    (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}
    (z : Word k K B C 0) (h : Word k K A B (-1)) (hz : wordD31 k K 0 z=0) :
    wordBoundaryRaw0_31 k K A C (coneWordComp31 k K jointDgRoofM0_21 z h) =
      wordComp0_31 k K A B C z (wordBoundaryRaw0_31 k K A B h) := by
  change wordD31 k K (-1) (coneWordComp31 k K jointDgRoofM0_21 z h) =
    wordComp0_31 k K A B C z (wordD31 k K (-1) h)
  rw [coneWordComp31_d k K jointDgRoofM0_21,hz,coneWordComp31_zero_left]
  have hsign : degreeSign k (0:ℤ)=1 := by simp [degreeSign]
  rw [hsign,one_smul,zero_add,coneWordComp31_comp0]

private theorem jointDgRoof_zeroComp21 (k : Type u) [Field k] [Algebra k R]
    (K : BoundedCoh R → Prop) {A B C : BoundedCoh R} (f : A ⟶ B) (g : B ⟶ C) :
    wordComp0_31 k K A B C (zeroWord k K (BoundedQuotient.ofChain (A:=B) (B:=C) g).val)
        (zeroWord k K (BoundedQuotient.ofChain (A:=A) (B:=B) f).val) =
      zeroWord k K (BoundedQuotient.ofChain (A:=A) (B:=C) (f ≫ g)).val :=
  (wordComp0_31_zeroWord k K (BoundedQuotient.ofChain (A:=B) (B:=C) g).val
    (BoundedQuotient.ofChain (A:=A) (B:=B) f).val).trans
    (congrArg (zeroWord k K) (ofChain_comp (A:=A) (B:=B) (C:=C) g f)).symm

variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable [Module.Projective R J'.M]
local notation "Kₚ" => nativePerfectK31 R

theorem literalJointStalkConeWordRoof_signedBoundary21 :
    let A := s.entryCok Q.down
    let B := s.entryCok T.down
    let C := ordinaryStalkCone31 (M:=A) (N:=B) g
    let C' := ordinaryStalkCone31 (M:=A) (N:=J') top.i
    let Z := nativeShift31 (object A) 1
    let pJ : C' ⟶ Z := actualNativeChainConeSourceProjection31
      (show object A ⟶ object J' from SYStalk.StalkComplex.morphism (M:=A) (N:=J') top.i)
    let pB : C ⟶ Z := ordinaryStalkConeNegativeSourceProjection21 (A:=A) (B:=B) g
    ∃ h : Word k Kₚ C Z (-1), wordBoundaryRaw0_31 k Kₚ C Z h =
      wordComp0_31 k Kₚ C C' Z (zeroWord k Kₚ (BoundedQuotient.ofChain (A:=C') (B:=Z) pJ).val)
        (literalJointStalkConeWordRoofCycle21 s (Q:=Q) (T:=T) J' S' top g).val -
      zeroWord k Kₚ (BoundedQuotient.ofChain (A:=C) (B:=Z) pB).val := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=A) (N:=B) g
  let C' := ordinaryStalkCone31 (M:=A) (N:=J') top.i
  let Z := nativeShift31 (object A) 1
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let V : E ⟶ C' := literalJointStalkConeRightCompare21 s (Q:=Q) (T:=T) J' S' top g
  let pJ : C' ⟶ Z := actualNativeChainConeSourceProjection31
    (show object A ⟶ object J' from SYStalk.StalkComplex.morphism (M:=A) (N:=J') top.i)
  let pB : C ⟶ Z := ordinaryStalkConeNegativeSourceProjection21 (A:=A) (B:=B) g
  let u := BoundedQuotient.ofChain (A:=E) (B:=C) U
  let v := BoundedQuotient.ofChain (A:=E) (B:=C') V
  let j := BoundedQuotient.ofChain (A:=C') (B:=Z) pJ
  let b := BoundedQuotient.ofChain (A:=C) (B:=Z) pB
  let zU := zeroWord k Kₚ u.val
  let zV := zeroWord k Kₚ v.val
  let zJ := zeroWord k Kₚ j.val
  let zB := zeroWord k Kₚ b.val
  let invU := (literalJointStalkConeWordInverseCycle21 s (Q:=Q) (T:=T) J' S' top g).val
  let roof := (literalJointStalkConeWordRoofCycle21 s (Q:=Q) (T:=T) J' S' top g).val
  have hC : Kₚ (NativeCone31.cone u.val u.property) :=
    literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g
  let β := nativeConePrimitiveB31 k Kₚ u.val u.property hC
  have hb : wordBoundaryRaw0_31 k Kₚ C C β =
      zeroWord k Kₚ (idHom C) - wordComp0_31 k Kₚ C E C zU invU :=
    nativeConePrimitiveB31_d k Kₚ u.val u.property hC
  have hzB : wordD31 k Kₚ 0 zB=0 :=
    LinearMap.mem_ker.mp (wordZeroCycle31 k Kₚ b.val b.property).property
  have hRaw : V ≫ pJ = U ≫ pB :=
    literalJointStalkCone_signedSourceProjection21 s (Q:=Q) (T:=T) J' S' top g
  have hPair : wordComp0_31 k Kₚ E C' Z zJ zV = wordComp0_31 k Kₚ E C Z zB zU :=
    (jointDgRoof_zeroComp21 k Kₚ V pJ).trans
      ((congrArg (fun f : E ⟶ Z => zeroWord k Kₚ (BoundedQuotient.ofChain (A:=E) (B:=Z) f).val)
        hRaw).trans (jointDgRoof_zeroComp21 k Kₚ U pB).symm)
  have hComp : wordComp0_31 k Kₚ C C Z zB (wordComp0_31 k Kₚ C E C zU invU) =
      wordComp0_31 k Kₚ C C' Z zJ roof := by
    calc
      _ = wordComp0_31 k Kₚ C E Z (wordComp0_31 k Kₚ E C Z zB zU) invU :=
        (coneWordComp31_assoc k Kₚ jointDgRoof00_21 jointDgRoof00_21
          jointDgRoof00_21 jointDgRoof00_21 zB zU invU).symm
      _ = wordComp0_31 k Kₚ C E Z (wordComp0_31 k Kₚ E C' Z zJ zV) invU :=
        congrArg (fun w : Word k Kₚ E Z 0 => wordComp0_31 k Kₚ C E Z w invU) hPair.symm
      _ = _ := coneWordComp31_assoc k Kₚ jointDgRoof00_21 jointDgRoof00_21
        jointDgRoof00_21 jointDgRoof00_21 zJ zV invU
  have hId : wordComp0_31 k Kₚ C C Z zB (zeroWord k Kₚ (idHom C)) = zB :=
    coneWordComp31_id_right k Kₚ jointDgRoof00_21 zB
  change ∃ h : Word k Kₚ C Z (-1),
    wordBoundaryRaw0_31 k Kₚ C Z h=wordComp0_31 k Kₚ C C' Z zJ roof-zB
  refine ⟨-coneWordComp31 k Kₚ jointDgRoofM0_21 zB β,?_⟩
  calc
    _ = -(zB-wordComp0_31 k Kₚ C C' Z zJ roof) := by
      rw [map_neg,jointDgRoof_postBoundary21 k Kₚ zB β hzB,hb,map_sub,hId,hComp]
    _ = _ := by abel

#print axioms literalJointStalkConeWordRoof_signedBoundary21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
