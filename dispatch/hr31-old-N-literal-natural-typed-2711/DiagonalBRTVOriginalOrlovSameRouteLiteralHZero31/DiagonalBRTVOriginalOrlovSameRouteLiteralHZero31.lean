import HigherReconstruction.DiagonalBRTVOriginalLiteralProjectionFunctor31
import HigherReconstruction.DiagonalBRTVOriginalOrlovLiteralNormalizationCore31

/-! The same existing BRTV/EP entry normalization promotes its
cycle-level square to all morphisms of the actual literal MF H⁰.
The chosen forward route is not recreated or presumed canonical. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

open DiagonalClasses (exacts)

private abbrev originalLiteralHZeroObjects31 (F : P k I) :=
  Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 F)

private def originalOrlovLiteralCokerComponent31 (N : OriginalOrlovEntryNormalization31 U nz)
    (Q : originalLiteralHZeroObjects31 A.normalized.potential) :
    (originalOrlovLiteralInverseH031 U nz).obj Q ≅ (originalLiteralProjectionFunctor31 U nz).obj Q := by
  cases Q with
  | mk Q => exact N.η Q

private theorem originalOrlovLiteralCokerComponent_cycle31 (N : OriginalOrlovEntryNormalization31 U nz)
    {Q T : Z2.Label A.normalized.potential}
    (x : (originalOrlovLiteralTable31 A.normalized.potential).ZMap Q T 0) :
    (originalOrlovLiteralInverseH031 U nz).map
        (show (⟨Q⟩ : originalLiteralHZeroObjects31 A.normalized.potential) ⟶ ⟨T⟩ from Table.degreeZero x) ≫
      (originalOrlovLiteralCokerComponent31 U nz N ⟨T⟩).hom =
    (originalOrlovLiteralCokerComponent31 U nz N ⟨Q⟩).hom ≫
      (originalLiteralProjectionFunctor31 U nz).map
        (show (⟨Q⟩ : originalLiteralHZeroObjects31 A.normalized.potential) ⟶ ⟨T⟩ from Table.degreeZero x) := by
  let f : (⟨Q⟩ : originalLiteralHZeroObjects31 A.normalized.potential) ⟶ ⟨T⟩ := Table.degreeZero x
  let c : originalOrlovEntryCohObj31 U Q ⟶ originalOrlovEntryCohObj31 U T :=
    U.singular.coh.fromMap
      (M:=(Source.presentation A e).entryCok Q.down) (N:=(Source.presentation A e).entryCok T.down)
      ((Source.presentation A e).onLiteralClosedCoker31 x)
  have h₁ : (originalLiteralProjectionFunctor31 U nz).map f = c :=
    originalLiteralProjectionFunctor_read31 U nz x
  have h₂ : (originalOrlovLiteralInverseH031 U nz).map f ≫ (N.η T).hom = (N.η Q).hom ≫ c :=
    N.on_cycle x
  exact h₂.trans (congrArg (fun z : originalOrlovEntryCohObj31 U Q ⟶ originalOrlovEntryCohObj31 U T =>
    (N.η Q).hom ≫ z) h₁.symm)

private theorem originalOrlovLiteralCokerComponent_natural31 (N : OriginalOrlovEntryNormalization31 U nz)
    {X Y : originalLiteralHZeroObjects31 A.normalized.potential} (f : X ⟶ Y) :
    (originalOrlovLiteralInverseH031 U nz).map f ≫ (originalOrlovLiteralCokerComponent31 U nz N Y).hom =
      (originalOrlovLiteralCokerComponent31 U nz N X).hom ≫ (originalLiteralProjectionFunctor31 U nz).map f := by
  obtain ⟨x,hx⟩ := (exacts ((originalOrlovLiteralTable31 A.normalized.potential).hom X.val Y.val) 0).mkQ_surjective f
  let g : X ⟶ Y := Table.degreeZero x
  have e : g = f := hx
  have h : (originalOrlovLiteralInverseH031 U nz).map g ≫ (originalOrlovLiteralCokerComponent31 U nz N Y).hom =
      (originalOrlovLiteralCokerComponent31 U nz N X).hom ≫ (originalLiteralProjectionFunctor31 U nz).map g :=
    originalOrlovLiteralCokerComponent_cycle31 U nz N x
  exact (congrArg (fun w : X ⟶ Y =>
    (originalOrlovLiteralInverseH031 U nz).map w ≫ (originalOrlovLiteralCokerComponent31 U nz N Y).hom) e.symm).trans
    (h.trans (congrArg (fun w : X ⟶ Y => (originalOrlovLiteralCokerComponent31 U nz N X).hom ≫
      (originalLiteralProjectionFunctor31 U nz).map w) e))

def originalOrlovLiteralCokerIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    originalOrlovLiteralInverseH031 U nz ≅ originalLiteralProjectionFunctor31 U nz :=
  NatIso.ofComponents (originalOrlovLiteralCokerComponent31 U nz N)
    (fun {_ _} f => originalOrlovLiteralCokerComponent_natural31 U nz N f)

#print axioms originalOrlovLiteralCokerIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
