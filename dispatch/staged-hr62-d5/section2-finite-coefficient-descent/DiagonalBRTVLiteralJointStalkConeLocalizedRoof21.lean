import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeComparePerfect21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeSignedSourceProjection21

/-! Localize the two exact legs of the chosen joint stalk cone.
Only the left leg is inverted, using projectivity of this same J'.
The resulting roof preserves the signed projection to the same A[1].
This does not assert an isomorphism of the right leg. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable [Module.Projective R J'.M]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalJointStalkConeLocalizedRoof21 :
    (((qAc R) ⋙ qPerf31 R).obj (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g)) ⟶
      (((qAc R) ⋙ qPerf31 R).obj (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i)) := by
  let K := (qAc R) ⋙ qPerf31 R
  let U := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let V := literalJointStalkConeRightCompare21 s (Q:=Q) (T:=T) J' S' top g
  letI : IsIso (K.map U) := literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J' S' top g
  exact inv (K.map U) ≫ K.map V

theorem literalJointStalkConeLocalizedRoof_signedSourceProjection21 :
    literalJointStalkConeLocalizedRoof21 s (Q:=Q) (T:=T) J' S' top g ≫
        ((qAc R) ⋙ qPerf31 R).map
          (show ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i ⟶
              nativeShift31 (object (s.entryCok Q.down)) 1 from
            actualNativeChainConeSourceProjection31
              (show object (s.entryCok Q.down) ⟶ object J' from
                SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i)) =
      ((qAc R) ⋙ qPerf31 R).map
        (ordinaryStalkConeNegativeSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g) := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let X := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C₁ := ordinaryStalkCone31 (M:=A) (N:=B) g
  let C₂ := ordinaryStalkCone31 (M:=A) (N:=J') top.i
  let Z := nativeShift31 (object A) 1
  let K := (qAc R) ⋙ qPerf31 R
  let U : X ⟶ C₁ := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let V : X ⟶ C₂ := literalJointStalkConeRightCompare21 s (Q:=Q) (T:=T) J' S' top g
  let f : C₂ ⟶ Z :=
    actualNativeChainConeSourceProjection31
      (show object A ⟶ object J' from SYStalk.StalkComplex.morphism (M:=A) (N:=J') top.i)
  let h : C₁ ⟶ Z := ordinaryStalkConeNegativeSourceProjection21 (A:=A) (B:=B) g
  letI : IsIso (K.map U) := literalJointStalkConeCompare_qPerfIsIso21 s (Q:=Q) (T:=T) J' S' top g
  have hs : V ≫ f=U ≫ h :=
    literalJointStalkCone_signedSourceProjection21 s (Q:=Q) (T:=T) J' S' top g
  change (inv (K.map U) ≫ K.map V) ≫ K.map f=K.map h
  calc
    _ = inv (K.map U) ≫ (K.map V ≫ K.map f) := Category.assoc _ _ _
    _ = inv (K.map U) ≫ K.map (V ≫ f) :=
      congrArg (fun e : K.obj X ⟶ K.obj Z => inv (K.map U) ≫ e) (Functor.map_comp K V f).symm
    _ = inv (K.map U) ≫ K.map (U ≫ h) :=
      congrArg (fun e : X ⟶ Z => inv (K.map U) ≫ K.map e) hs
    _ = inv (K.map U) ≫ (K.map U ≫ K.map h) :=
      congrArg (fun e : K.obj X ⟶ K.obj Z => inv (K.map U) ≫ e) (Functor.map_comp K U h)
    _ = _ := by rw [← Category.assoc,IsIso.inv_hom_id,Category.id_comp]

#print axioms literalJointStalkConeLocalizedRoof21
#print axioms literalJointStalkConeLocalizedRoof_signedSourceProjection21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
