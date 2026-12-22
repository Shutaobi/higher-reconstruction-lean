import HigherReconstruction.DiagonalBRTVCWOriginalRawConeSmallTargetConnecting31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31

/-! Read the first arrow of the same actual small cone Test. Its closure
and class retain the original f: the canonical CW map evaluated on its
native zero-word chain cycle gives the same bounded Θ(f). No geometry
of a triangle or other choice of its third object is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open DiagonalTower (Chain)
open DiagonalClasses (cls)
open BoundedSingularHom (thetaCycle)
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "CWf" => actualCW73FirstDerivedHomInvariant31 (R:=R) k
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem actualCWSmallRawConeFirstClass_eq_theta31 {A B : BoundedCoh R} (f : A ⟶ B) :
    let X := chainCone31 f
    let t : (SY).Test A B X := actualCWSmallRawConeTest31 k s hCW f
    let a : (SY).Hom A B 0 := Table.degreeZero t.f
    let b : (SY).Hom A B 0 := (Th).map f
    a = b := by
  let X := chainCone31 f
  let t : (SY).Test A B X := actualCWSmallRawConeTest31 k s hCW f
  let c : (SY).ZMap A B 0 := thetaCycle k (show Chain A.cochain B.cochain from f)
  have h : t.f = c := by
    apply Subtype.ext
    change (((CWa).f A B).app 0 (nativeWordRawChainConeTest31 k KP f).f.val).down = c.val
    rw [nativeWordRawChainConeTest_f31, nativeWordChainCycle_val31]
    let z := (ofChain (A:=A) (B:=B) f).val
    change actualSYWordEval31 k CWf A B 0 (zeroWord k KP z) = c.val
    exact (actualSYWordEval_zero31 k CWf 0 z).trans
      ((actualSYWordThetaCycle_val31 k CWf f).symm.trans
        (congrArg Subtype.val (actualSYWordThetaCycle_same31 k CWf f)))
  exact congrArg (cls ((SY).hom A B) 0) h

#print axioms actualCWSmallRawConeFirstClass_eq_theta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
