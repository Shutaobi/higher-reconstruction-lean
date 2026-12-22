import HigherReconstruction.DiagonalBRTVCWOriginalRawConeSmallTargetConnecting31
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21

/-! The actual native periodic triangle for the same small SY Test.
The first two arrows are literally that pushed/dropped Test's f and i.
The last arrow is the small grade of the CW image of the *specified*
source connector, represented by the positive second slot, not a new
connecting-class choice. Uses no geometric Dist comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open TableHomLift31 (liftHGradeEquiv31)
open DiagonalClasses (cls onH)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SY" => actualSYTable31 k (R:=R)
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "CP" => actualNativeTestPeriodicCat31 SY
local notation "gr" => actualNativeTestPeriodicGrade31 SY

theorem actualCWSmallRawConeNativeTriangle_ordered21 {A B : BoundedCoh R} (g : A ⟶ B) :
    let X := chainCone31 g
    let t := actualCWSmallRawConeTest31 k s hCW g
    let z := onH ((CWa).f X A) (0+1)
      (cls ((WW).hom X A) (0+1) (nativeWordRawChainConeSourceCycle31 k KP g))
    (CP).Triangle
      ((gr) A B 0 (Table.degreeZero t.f)).val
      ((gr) B X 0 (Table.degreeZero t.i)).val
      ((gr) X A (0+1) ((liftHGradeEquiv31 ((SY).hom X A) (0+1)).symm z)).val := by
  let X := chainCone31 g
  let t := actualCWSmallRawConeTest31 k s hCW g
  let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW g
  let e := liftHGradeEquiv31 ((SY).hom X A) (0+1)
  let z := onH ((CWa).f X A) (0+1)
    (cls ((WW).hom X A) (0+1) (nativeWordRawChainConeSourceCycle31 k KP g))
  have hread : e (actualNativeTestConnectingClass31 t ht) = z :=
    (actualCWSmallRawConeConnecting_liftGrade31 k s hCW g).trans
      (congrArg (onH ((CWa).f X A) (0+1)) (nativeWordRawChainConeConnecting_class31 k KP g))
  have hδ : actualNativeTestConnectingClass31 t ht = e.symm z :=
    e.injective (hread.trans (e.apply_symm_apply z).symm)
  have tri := nativeTestPeriodicTriangle21 t ht
  rw [hδ] at tri
  exact tri

#print axioms actualCWSmallRawConeNativeTriangle_ordered21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
