import HigherReconstruction.DiagonalBRTVCWOriginalRawConeThetaEdges31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31
import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21

/-! The exact positive source projection in the fixed cokernel-row
square and in the actual canonical CW cone connector is the same class.
The input chain arrow is the original stalk of g. Neither the row nor
the SY connective class is changed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (cls onH onH_cls)
open BoundedSingularHom (thetaCycle)
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGradeEquiv31_cls)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SY" => actualSYTable31 k (R:=R)
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem actualCWStalkConePositiveProjection_liftTheta21 {A B : Coh R}
    (g : A.M →ₗ[R] B.M) :
    let X := ordinaryStalkCone31 g
    let Y := nativeShift31 (object A) 1
    let p : X ⟶ Y := ordinaryStalkConePositiveSourceProjection21 g
    onH ((CWa).f X Y) 0 (Table.degreeZero (nativeWordChainCycle31 k KP p)) =
      liftHGradeEquiv31 ((SY).hom X Y) 0 ((Th).map p) := by
  let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
  let X : BoundedCoh R := ordinaryStalkCone31 g
  let Y : BoundedCoh R := nativeShift31 (object A) 1
  let p : X ⟶ Y := ordinaryStalkConePositiveSourceProjection21 g
  let a : (WW).ZMap X Y 0 := nativeWordChainCycle31 k KP p
  let t : (SY).ZMap X Y 0 := thetaCycle k (show Chain X.cochain Y.cochain from p)
  change onH ((CWa).f X Y) 0 (cls ((WW).hom X Y) 0 a) =
    liftHGradeEquiv31 ((SY).hom X Y) 0 (cls ((SY).hom X Y) 0 t)
  rw [onH_cls, liftHGradeEquiv31_cls]
  apply congrArg (cls ((liftTable SY).hom X Y) 0)
  apply Subtype.ext
  change (((CWa).f X Y).app 0 a.val) = ULift.up t.val
  have h : (((CWa).f X Y).app 0 a.val).down = t.val :=
    actualCWChosenRawConeProjectionThetaRead31 k s hCW f
  exact (ULift.up_down _).symm.trans (congrArg ULift.up h)

#print axioms actualCWStalkConePositiveProjection_liftTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
