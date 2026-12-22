import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVTableHomLiftTest31
import HigherReconstruction.DiagonalBRTVNativeWordRawChainConeConnecting31

/-! A target Test on the actual small SY Hom, for this exact canonical
CW arrow and this same raw cone. Its identity lift is not reselected:
push the original identity lift in both cone coordinates, then remove
the literal Hom lift. Read its connecting class via the same lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open TableHomLift31 (liftTable downTest31 downTest_represents31 liftHGradeEquiv31
  liftHGradeEquiv31_cls upCycleGrade31)
open DiagonalTriangle (mappingCone)
open DiagonalClasses (cls onCycles onH onH_cls)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {f : P k I}
variable (s : Fibre k R f) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SY" => actualSYTable31 k (R:=R)
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW

def actualCWSmallRawConeTest31 {A B : BoundedCoh R} (g : A ⟶ B) :
    (SY).Test A B (chainCone31 g) :=
  downTest31 ((nativeWordRawChainConeTest31 k KP g).push (CWa))

theorem actualCWSmallRawConeTest_represents31 {A B : BoundedCoh R} (g : A ⟶ B) :
    (actualCWSmallRawConeTest31 k s hCW g).represents :=
  downTest_represents31 ((nativeWordRawChainConeTest31 k KP g).push (CWa))
    (((nativeWordRawChainConeTest31 k KP g).push_iff (CWa)).mpr
      (nativeWordRawChainConeTest_represents31 k KP g))

private theorem actualCWSmallTypedZeroBoundary31 (D : DiagonalTower.Cochain.{u,w} k) :
    cast (congrArg D.X (show (-1:ℤ)+1=0 by decide)) (D.d (-1) 0) = (0 : D.X 0) := by
  have castZero {i j : ℤ} (e : i=j) :
      cast (congrArg D.X e) (0 : D.X i) = (0 : D.X j) := by
    cases e
    rfl
  exact (congrArg (cast (congrArg D.X (show (-1:ℤ)+1=0 by decide)))
    (map_zero (D.d (-1)))).trans (castZero (show (-1:ℤ)+1=0 by decide))

def actualCWSmallRawConeIdLift31 {A B : BoundedCoh R} (g : A ⟶ B) :
    NativeTestIdConeLift31 (actualCWSmallRawConeTest31 k s hCW g) := by
  let X := chainCone31 g
  let c : (WW).Test A B X := nativeWordRawChainConeTest31 k KP g
  let t : (SY).Test A B X := actualCWSmallRawConeTest31 k s hCW g
  let z : NativeTestIdConeLift31 c := nativeWordRawChainConeIdLift31 k KP g
  let v := onCycles (c.vertical (CWa) X) 0 z.x
  let x : (mappingCone (Table.post X t.f)).X 0 := (v.val.1.down,v.val.2.down)
  have hx : (mappingCone (Table.post X t.f)).d 0 x = 0 :=
    Prod.ext (congrArg ULift.down (congrArg Prod.fst v.property))
      (congrArg ULift.down (congrArg Prod.snd v.property))
  have hz := z.eq
  change (c.check X).app 0 z.x.val +
    cast (congrArg ((WW).hom X X).X (show (-1:ℤ)+1=0 by decide))
      (((WW).hom X X).d (-1) 0) = (WW).id X at hz
  have hsource : (c.check X).app 0 z.x.val = (WW).id X := by
    rw [actualCWSmallTypedZeroBoundary31 k,add_zero] at hz
    exact hz
  have htarget : (t.check X).app 0 x = (SY).id X :=
    congrArg ULift.down ((c.commute (CWa) X 0 z.x.val).trans
      ((congrArg (((CWa).f X X).app 0) hsource).trans ((CWa).one X)))
  refine ⟨⟨x,hx⟩,0,?_⟩
  change (t.check X).app 0 x +
    cast (congrArg ((SY).hom X X).X (show (-1:ℤ)+1=0 by decide))
      (((SY).hom X X).d (-1) 0) = (SY).id X
  rw [actualCWSmallTypedZeroBoundary31 k,add_zero,htarget]

theorem actualCWSmallRawConeConnecting_liftGrade31 {A B : BoundedCoh R} (g : A ⟶ B) :
    let X := chainCone31 g
    liftHGradeEquiv31 ((SY).hom X A) (0+1)
        (actualNativeTestConnectingClass31 (actualCWSmallRawConeTest31 k s hCW g)
          (actualCWSmallRawConeTest_represents31 k s hCW g)) =
      onH ((CWa).f X A) (0+1) (actualNativeTestConnectingClass31
        (nativeWordRawChainConeTest31 k KP g) (nativeWordRawChainConeTest_represents31 k KP g)) := by
  let X := chainCone31 g
  let t := actualCWSmallRawConeTest31 k s hCW g
  let v := actualCWSmallRawConeIdLift31 k s hCW g
  let b := actualNativeConeSecondCycle31 (Table.post X t.f) v.x
  let a := nativeWordRawChainConeSourceCycle31 k KP g
  have hread : upCycleGrade31 ((SY).hom X A) (0+1) b =
      onCycles ((CWa).f X A) (0+1) a := by
    apply Subtype.ext
    exact ULift.up_down _
  calc
    _ = liftHGradeEquiv31 ((SY).hom X A) (0+1) (cls ((SY).hom X A) (0+1) b) :=
      congrArg (liftHGradeEquiv31 ((SY).hom X A) (0+1))
        (actualNativeTestConnectingClass_anyLift31 t (actualCWSmallRawConeTest_represents31 k s hCW g) v)
    _ = cls ((liftTable SY).hom X A) (0+1) (upCycleGrade31 ((SY).hom X A) (0+1) b) :=
      liftHGradeEquiv31_cls ((SY).hom X A) (0+1) b
    _ = cls ((liftTable SY).hom X A) (0+1) (onCycles ((CWa).f X A) (0+1) a) :=
      congrArg (cls ((liftTable SY).hom X A) (0+1)) hread
    _ = _ := by rw [nativeWordRawChainConeConnecting_class31, onH_cls]

#print axioms actualCWSmallRawConeTest_represents31
#print axioms actualCWSmallRawConeIdLift31
#print axioms actualCWSmallRawConeConnecting_liftGrade31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
