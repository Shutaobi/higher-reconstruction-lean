import HigherReconstruction.DiagonalBRTVNativeWordMarkedHZeroFromEmbedding31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom

/-! Read a zero word through a genuine supplied native Word embedding
and a chain map into the actual singular Yoneda Hom. The concrete
criterion is a stage-zero representative whose rows have the precise
ordinary Θ shape. This does not assume the H⁰ equality, construct the
embedding/read map, or replace the full colimit by a finite window. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open CategoryTheory BoundedCoh PointRecovery PointRecovery.Morita
open TableHomLift31 SYStalk
open DiagonalTower (Chain)
open DiagonalClasses (cls onH onH_cls)
open SYStalk.BoundedSingularHom (cochain j firstIota firstIota_thetaClass)
universe u w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w} (T : Table.{u,u,w} k O)
variable (E : (nativeWordTable31 k K).Embedding (liftTable T))

theorem ordinaryWord_to_SyHZero31 {A B : BoundedCoh R} (f : A ⟶ B)
    (read : Chain ((liftTable T).hom (E.obj A) (E.obj B)) (cochain k A B))
    (v : BoundedSingularStage.Carrier k A B 0 0)
    (hread : read.app 0 ((E.arrow.f A B).app 0
        (wordZeroCycle31 k K (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property).val) =
      j k A B 0 0 v)
    (hzero : ∀ i : ℤ, v 0 i = atZero k (M:=A.term i) (N:=B.term i) (f.app i))
    (hpos : ∀ (p : ℕ) (i : ℤ), v (p+1) i = 0) :
    onH read 0
      (liftHZeroEquiv31 T (E.obj A) (E.obj B)
        ((nativeWordToOriginalHZero31 k K T E).map (wordHZeroChain31 k K f))) =
      onH (firstIota k A B) 0 (BoundedFirstY.thetaClass k (A:=A) (B:=B) f) := by
  have hv : v = BoundedTheta.thetaChain k (A:=A) (B:=B) f := by
    funext p i
    cases p with
    | zero => exact hzero i
    | succ p =>
      simpa only [BoundedTheta.thetaChain, BoundedTheta.thetaHomogeneous_positive] using hpos p i
  unfold wordHZeroChain31
  rw [nativeWordToOriginalHZero31_zeroWord, LinearEquiv.apply_symm_apply,
    onH_cls, onH_cls, firstIota_thetaClass]
  apply congrArg (cls (cochain k A B) 0)
  exact Subtype.ext (hread.trans (congrArg (j k A B 0 0) hv))

section Selected
open SYStalk.StalkBounded (object)
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalRight
variable {I : Type u} [Fintype I] [IsLocalRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "U" => object (s.cokernel (point hb))
local notation "V" => object (Coh.residue R)

theorem qPerf_selected_original_to_SyHZero31
    (Eₚ : (nativeWordTable31 k (nativePerfectK31 R)).Embedding (liftTable T))
    (read : Chain ((liftTable T).hom (Eₚ.obj U) (Eₚ.obj V)) (cochain k U V))
    (v : BoundedSingularStage.Carrier k U V 0 0)
    (hread : read.app 0 ((Eₚ.arrow.f U V).app 0
        (wordZeroCycle31 k (nativePerfectK31 R) (ofChain (selectedArrow s h hb)).val
          (ofChain (selectedArrow s h hb)).property).val) = j k U V 0 0 v)
    (hzero : ∀ i : ℤ, v 0 i =
      atZero k (M:=(U).term i) (N:=(V).term i) ((selectedArrow s h hb).app i))
    (hpos : ∀ (p : ℕ) (i : ℤ), v (p+1) i = 0) :
    onH read 0
      (liftHZeroEquiv31 T (Eₚ.obj U) (Eₚ.obj V)
        ((nativeWordToOriginalHZero31 k (nativePerfectK31 R) T Eₚ).map
          ((wordImageAfterPerf31 k).map ((qPerf31 R).map (selectedAc s h hb))))) =
      onH (firstIota k U V) 0 (BoundedFirstY.thetaClass k (A:=U) (B:=V) (selectedArrow s h hb)) := by
  rw [wordImageAfterPerf_selected31, ← wordHZeroChain_selected31 k (nativePerfectK31 R) s h hb]
  exact ordinaryWord_to_SyHZero31 k (nativePerfectK31 R) T Eₚ (selectedArrow s h hb) read v hread hzero hpos

end Selected

#print axioms ordinaryWord_to_SyHZero31
#print axioms qPerf_selected_original_to_SyHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
