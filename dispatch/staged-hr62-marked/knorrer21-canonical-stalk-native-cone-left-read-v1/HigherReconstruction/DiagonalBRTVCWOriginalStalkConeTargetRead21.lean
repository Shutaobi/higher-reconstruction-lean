import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVNativeWordRawChainCone31
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsLeftProjection21

/-! The second arrow of the actual native Word cone Test is the
precise ordinary stalk-cone target inclusion in the qPerf left square.
Its actual CW cochain image reads as the native Θ of that same arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open StalkBounded
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
  (literalOrdinaryStalkConeTargetInclusion21)
open DiagonalTower (Chain)
open BoundedSingularHom (thetaCycle)
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "KP" => nativePerfectK31 R

theorem actualNativeStalkConeTest_iSameOrdinary21 {A B : Coh R} (g : A.M →ₗ[R] B.M) :
    let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
    (nativeWordRawChainConeTest31 k KP f).i =
      nativeWordChainCycle31 k KP (literalOrdinaryStalkConeTargetInclusion21 g) := by
  let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
  change (nativeWordRawChainConeTest31 k KP f).i =
    nativeWordChainCycle31 k KP (actualNativeChainConeTargetInclusion31 f)
  refine (nativeWordRawChainConeTest_i31 k KP f).trans ?_
  apply congrArg (nativeWordChainCycle31 k KP)
  rfl

variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "CWf" => actualCW73FirstDerivedHomInvariant31 (R:=R) k

theorem actualCWStalkConeTest_iSameTheta21 {A B : Coh R} (g : A.M →ₗ[R] B.M) :
    let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
    (((CWa).f (object B) (ordinaryStalkCone31 g)).app 0
      (nativeWordRawChainConeTest31 k KP f).i.val).down =
      (thetaCycle k (show Chain (object B).cochain (ordinaryStalkCone31 g).cochain from
        literalOrdinaryStalkConeTargetInclusion21 g)).val := by
  let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
  let i : object B ⟶ ordinaryStalkCone31 g := literalOrdinaryStalkConeTargetInclusion21 g
  let z := (ofChain (A:=object B) (B:=ordinaryStalkCone31 g) i).val
  change (((CWa).f (object B) (ordinaryStalkCone31 g)).app 0
    (nativeWordRawChainConeTest31 k KP f).i.val).down =
      (thetaCycle k (show Chain (object B).cochain (ordinaryStalkCone31 g).cochain from i)).val
  rw [actualNativeStalkConeTest_iSameOrdinary21 k g, nativeWordChainCycle_val31]
  change actualSYWordEval31 k CWf (object B) (ordinaryStalkCone31 g) 0 (zeroWord k KP z) = _
  exact (actualSYWordEval_zero31 k CWf 0 z).trans
    ((actualSYWordThetaCycle_val31 k CWf i).symm.trans
      (congrArg Subtype.val (actualSYWordThetaCycle_same31 k CWf i)))

#print axioms actualNativeStalkConeTest_iSameOrdinary21
#print axioms actualCWStalkConeTest_iSameTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
