import HigherReconstruction.DiagonalBRTVCWOriginalSmallRawConeFirstClass31
import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31

/-! Read the precise degree-zero CWa value on the already fixed native
zero word as the lift of the same Θ(f). This uses the checked first
arrow of that Test and the literal Hom universe lift, not a new
zero-word evaluator or an ordinary-equivalence choice. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open DiagonalClasses (cls onH onH_cls)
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

theorem actualCWNativeWordChain_liftTheta31 {A B : BoundedCoh R} (f : A ⟶ B) :
    onH ((CWa).f A B) 0 (Table.degreeZero (nativeWordChainCycle31 k KP f)) =
      liftHGradeEquiv31 ((SY).hom A B) 0 ((Th).map f) := by
  let t : (SY).Test A B (chainCone31 f) := actualCWSmallRawConeTest31 k s hCW f
  let w : (WW).Test A B (chainCone31 f) := nativeWordRawChainConeTest31 k KP f
  have ht : Table.degreeZero t.f = (Th).map f :=
    actualCWSmallRawConeFirstClass_eq_theta31 k s hCW f
  calc
    _ = liftHGradeEquiv31 ((SY).hom A B) 0 (Table.degreeZero t.f) := by
      rw [← nativeWordRawChainConeTest_f31 k KP f]
      change onH ((CWa).f A B) 0 (cls ((WW).hom A B) 0 w.f) =
        liftHGradeEquiv31 ((SY).hom A B) 0 (cls ((SY).hom A B) 0 t.f)
      rw [onH_cls, liftHGradeEquiv31_cls]
      apply congrArg (cls ((liftTable SY).hom A B) 0)
      apply Subtype.ext
      let z := ((CWa).f A B).app 0 w.f.val
      change z = ULift.up t.f.val
      exact (ULift.up_down z).symm.trans (congrArg ULift.up (show z.down = t.f.val from rfl))
    _ = _ := congrArg (liftHGradeEquiv31 ((SY).hom A B) 0) ht

#print axioms actualCWNativeWordChain_liftTheta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
