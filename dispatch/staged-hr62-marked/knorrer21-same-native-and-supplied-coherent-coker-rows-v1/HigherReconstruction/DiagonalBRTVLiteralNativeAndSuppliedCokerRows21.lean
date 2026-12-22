import HigherReconstruction.DiagonalBRTVExactTopSuppliedPushoutFiniteCoh21
import HigherReconstruction.DiagonalBRTVExactTopSuppliedPushoutBottomExact21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerExactRow21

/-! Put the original closed cone row and the supplied ordinary
pushout row on exactly the two original Coker labels. The
underlying module W and both of its actual arrow reads are
unchanged. No Frobenius triangulation assertion is made here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory CategoryTheory.Limits
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalCokerRowsNativeTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalCokerRowsNativeTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalNativeClosedCokerBottomSlice21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x)) :
    Slice R (s.entryCok T.down).M (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M where
  i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  p := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  inj := (literalStandardClosedCoker_shortExactR21 s a hnz).1
  onto := (literalStandardClosedCoker_shortExactR21 s a hnz).2.1
  exactness := (literalStandardClosedCoker_shortExactR21 s a hnz).2.2

theorem literalNativeClosedCokerBottomSlice_reads21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x)) :
    (∀ x, (literalNativeClosedCokerBottomSlice21 s a hnz).i (s.onLiteralClosedCoker31 a x) =
      literalStandardClosedCokerBottomR21 s a (literalShiftInclR31 s Q.down x)) ∧
    (∀ z, (literalNativeClosedCokerBottomSlice21 s a hnz).p (literalStandardClosedCokerBottomR21 s a z) =
      literalSignedShiftQuotientR21 s Q.down z) :=
  ⟨fun x => (literalStandardClosedCoker_pushSquareR21 s a x).symm,
    literalStandardClosedPositive_onFreeLegR21 s a⟩

section Other
variable (J' S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R (s.entryCok T.down).M ⟶ W} {bW : ModuleCat.of R J'.M ⟶ W}
variable (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW)

def literalSuppliedThirdCokerCoh21 : Coh R :=
  exactTop_suppliedPushoutCoherent21 top g hW

def literalSuppliedCokerBottomSlice21 :
    Slice R (s.entryCok T.down).M (literalSuppliedThirdCokerCoh21 s J' S' top g hW).M S'.M :=
  Slice.exactTop_suppliedPushoutBottomSlice21 top g hW

theorem literalSuppliedCokerBottomSlice_reads21 :
    (literalSuppliedCokerBottomSlice21 s J' S' top g hW).i = iW.hom ∧
      (literalSuppliedCokerBottomSlice21 s J' S' top g hW).p =
        (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom ∧
      (∀ x, (literalSuppliedCokerBottomSlice21 s J' S' top g hW).i (g x) = bW.hom (top.i x)) ∧
      (∀ z : J'.M, (literalSuppliedCokerBottomSlice21 s J' S' top g hW).p (bW.hom z) = top.p z) := by
  have he := moduleCatSameSpanPushoutIso_pointwise21
    (Slice.exactTop_auxiliaryModuleCatPushout21 top g) hW
  let e := Slice.exactTop_auxiliaryToSuppliedIso21 top g hW
  refine ⟨rfl,rfl,?_,(Slice.exactTop_suppliedPushoutBottomSlice_reads21 top g hW).2.2⟩
  intro x
  have hi : e.hom.hom (Slice.topPushoutIncl21 top g (g x)) = iW.hom (g x) := he.1 (g x)
  have hb : e.hom.hom (Slice.topPushoutFreeLeg21 top g (top.i x)) = bW.hom (top.i x) := he.2.1 (top.i x)
  exact hi.symm.trans ((congrArg (fun z => e.hom.hom z) (Slice.topPushout_left21 top g x)).trans hb)

end Other

#print axioms literalNativeClosedCokerBottomSlice21
#print axioms literalNativeClosedCokerBottomSlice_reads21
#print axioms literalSuppliedThirdCokerCoh21
#print axioms literalSuppliedCokerBottomSlice21
#print axioms literalSuppliedCokerBottomSlice_reads21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
