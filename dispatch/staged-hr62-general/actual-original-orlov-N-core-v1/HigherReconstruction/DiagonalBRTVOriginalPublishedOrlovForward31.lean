import HigherReconstruction.DiagonalBRTVOriginalOrlovLiteralNormalizationCore31

/-! Isolate the current fixture identification from the published
BRTV/EP normalization. A natural isomorphism of the chosen FORWARD
route to the canonical published functor transfers the published
cokernel law to its actual chosen inverse. No equality of arbitrary
routes is inferred from their endpoint matches. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- The named BRTV/EP inverse-cokernel statement expressed for a
given equivalence on the same concrete model and projection.
Its application to the published `ψ` is separate from whether
the current U.forward actually realizes `ψ`. -/
structure PublishedEntryCokerReadback31
    (Eψ : Table.OriginalHZeroObj31 U.singular.model.dg ≌ Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential)) where
  η (Q : Z2.Label A.normalized.potential) :
      Eψ.inverse.obj ⟨Q⟩ ≅ originalOrlovEntryCohObj31 U Q
  on_cycle {Q T : Z2.Label A.normalized.potential} (x : (originalOrlovLiteralTable31 A.normalized.potential).ZMap Q T 0) :
    Eψ.inverse.map (show (⟨Q⟩ : Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential)) ⟶ ⟨T⟩ from Table.degreeZero x) ≫ (η T).hom =
      (η Q).hom ≫ U.singular.coh.fromMap (M:=(Source.presentation A e).entryCok Q.down) (N:=(Source.presentation A e).entryCok T.down)
        ((Source.presentation A e).onLiteralClosedCoker31 x)

/-- It is enough to identify the forward functor, not to conjure an
extra equality of two independently chosen quasi-inverses. -/
def originalOrlovEntryNorm_of_published_forward31
    (Eψ : Table.OriginalHZeroObj31 U.singular.model.dg ≌ Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential))
    (hψ : ((U.orlov.forward (Source.regular_fibre A nz)).originalHZeroEquiv31).functor ≅ Eψ.functor)
    (Nψ : PublishedEntryCokerReadback31 U Eψ) : OriginalOrlovEntryNormalization31 U nz := by
  let j : originalOrlovLiteralInverseH031 U nz ≅ Eψ.inverse := CategoryTheory.Iso.isoInverseOfIsoFunctor hψ
  refine { η := fun Q => (j.app ⟨Q⟩).trans (Nψ.η Q), on_cycle := ?_ }
  intro Q T x
  let f : (⟨Q⟩ : Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential)) ⟶ ⟨T⟩ := Table.degreeZero x
  let g : originalOrlovEntryCohObj31 U Q ⟶ originalOrlovEntryCohObj31 U T :=
    U.singular.coh.fromMap (M:=(Source.presentation A e).entryCok Q.down) (N:=(Source.presentation A e).entryCok T.down) ((Source.presentation A e).onLiteralClosedCoker31 x)
  have hj := j.hom.naturality f
  have hn : Eψ.inverse.map f ≫ (Nψ.η T).hom = (Nψ.η Q).hom ≫ g := Nψ.on_cycle x
  change (originalOrlovLiteralInverseH031 U nz).map f ≫ (j.hom.app ⟨T⟩ ≫ (Nψ.η T).hom) =
    (j.hom.app ⟨Q⟩ ≫ (Nψ.η Q).hom) ≫ g
  calc
    _ = ((originalOrlovLiteralInverseH031 U nz).map f ≫ j.hom.app ⟨T⟩) ≫ (Nψ.η T).hom :=
      (Category.assoc _ _ _).symm
    _ = (j.hom.app ⟨Q⟩ ≫ Eψ.inverse.map f) ≫ (Nψ.η T).hom :=
      congrArg (fun z => z ≫ (Nψ.η T).hom) hj
    _ = j.hom.app ⟨Q⟩ ≫ (Eψ.inverse.map f ≫ (Nψ.η T).hom) := Category.assoc _ _ _
    _ = j.hom.app ⟨Q⟩ ≫ ((Nψ.η Q).hom ≫ g) := congrArg (fun z => j.hom.app ⟨Q⟩ ≫ z) hn
    _ = _ := (Category.assoc _ _ _).symm

#print axioms originalOrlovEntryNorm_of_published_forward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
