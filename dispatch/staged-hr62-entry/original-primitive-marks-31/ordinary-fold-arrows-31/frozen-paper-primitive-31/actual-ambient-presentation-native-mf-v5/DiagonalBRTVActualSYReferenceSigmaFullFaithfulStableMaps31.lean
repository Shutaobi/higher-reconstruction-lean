import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaPresentedStalkCover31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31

/-! The exact Buchweitz Hom input is a statement about *ordinary*
coherent maps on the actual two entry cokernels, not an assumed
full/faithful result for the matrix factorization functor. From this
input, the native 1668 lift and factor-through criterion prove actual
Σ fullness and faithfulness on the same H⁰ categories. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open DiagonalClasses (pick cls_pick)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

private abbrev actualLiteralStableTable31 (F : P k I) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => actualLiteralStableTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "Σₒ" => actualSYReferenceLiteralCokerFunctor31 k s a

structure ActualSYEntryCokStableMaps31 : Prop where
  onto (Q T : Z2.Label F) :
    Function.Surjective ((S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down))
  equal_iff (Q T : Z2.Label F)
      (f g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) f =
      (S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g ↔
      ∃ P : Coh R, Module.Projective R P.M ∧
        ∃ (α : (s.entryCok Q.down).M →ₗ[R] P.M) (β : P.M →ₗ[R] (s.entryCok T.down).M),
          f - g = β.comp α

theorem actualSYReferenceSigmaFullOfStableMaps31 (h : ActualSYEntryCokStableMaps31 k s) :
    (Σₒ).Full := by
  refine ⟨?_⟩
  intro Q T x
  obtain ⟨f,hf⟩ := h.onto Q.val T.val x
  obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 (Q:=Q.val) (T:=T.val) a.nonzerodivisor f
  refine ⟨Table.degreeZero y,?_⟩
  exact (actualSYReferenceLiteralCokerFunctor_read31 k s a y).trans
    ((congrArg ((S).coh.fromMap (M:=s.entryCok Q.val.down) (N:=s.entryCok T.val.down)) hy).trans hf)

theorem actualSYReferenceSigmaFaithfulOfStableMaps31 (h : ActualSYEntryCokStableMaps31 k s) :
    (Σₒ).Faithful := by
  refine ⟨?_⟩
  intro Q T f g hfg
  let D := (ℒ).hom Q.val T.val
  let x : (ℒ).ZMap Q.val T.val 0 := pick D 0 f
  let y : (ℒ).ZMap Q.val T.val 0 := pick D 0 g
  have hx : Table.degreeZero x = f := cls_pick _
  have hy : Table.degreeZero y = g := cls_pick _
  let q := (Σₒ)
  have ht : (S).coh.fromMap (M:=s.entryCok Q.val.down) (N:=s.entryCok T.val.down)
      (s.onLiteralClosedCoker31 x) =
      (S).coh.fromMap (M:=s.entryCok Q.val.down) (N:=s.entryCok T.val.down)
        (s.onLiteralClosedCoker31 y) := calc
    _ = q.map (Table.degreeZero x) := (actualSYReferenceLiteralCokerFunctor_read31 k s a x).symm
    _ = q.map f := congrArg (fun z : Q ⟶ T => q.map z) hx
    _ = q.map g := hfg
    _ = q.map (Table.degreeZero y) := (congrArg (fun z : Q ⟶ T => q.map z) hy).symm
    _ = _ := actualSYReferenceLiteralCokerFunctor_read31 k s a y
  have hc := (s.originalLiteralStableCoker_class_iff31 x y a.nonzerodivisor).mpr
    ((h.equal_iff Q.val T.val _ _).mp ht)
  exact hx.symm.trans (hc.trans hy)

theorem actualSYReferenceSigmaEquivOfStalksAndStableMaps31
    (cover : ActualSYPresentedStalkCover31 k s) (h : ActualSYEntryCokStableMaps31 k s) :
    (Σₒ).IsEquivalence :=
  actualSYReferenceSigmaIsEquivalenceOfPresentedStalks31 k s a cover
    (actualSYReferenceSigmaFullOfStableMaps31 k s a h)
    (actualSYReferenceSigmaFaithfulOfStableMaps31 k s a h)

#print axioms ActualSYEntryCokStableMaps31
#print axioms actualSYReferenceSigmaFullOfStableMaps31
#print axioms actualSYReferenceSigmaFaithfulOfStableMaps31
#print axioms actualSYReferenceSigmaEquivOfStalksAndStableMaps31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
