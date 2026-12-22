import HigherReconstruction.DiagonalBRTVOriginalOrlovSameRouteLiteralHZero31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0FoldEntry31

/-! On the actual printed primitive and whole matrix factorizations,
read the same chosen Orlov inverse on the existing closed inclusion
and retraction. This is H0 of the literal printed maps, not an
arbitrary lift of a projector or a new primitive-model comparison. -/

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

abbrev frozenPrintedOrlovPartObj31 (A : Split k I J) :
    Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential) :=
  ⟨frozenPrintedPartLabel31 A⟩

abbrev frozenPrintedOrlovWholeObj31 (A : Split k I J) :
    Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential) :=
  ⟨frozenPrintedWholeLabel31 A⟩

def frozenPrintedOrlovLiteralInc31 (A : Split k I J) :
    frozenPrintedOrlovPartObj31 A ⟶ frozenPrintedOrlovWholeObj31 A :=
  Table.degreeZero (frozenPrintedEntryInc31 A)

def frozenPrintedOrlovLiteralRet31 (A : Split k I J) :
    frozenPrintedOrlovWholeObj31 A ⟶ frozenPrintedOrlovPartObj31 A :=
  Table.degreeZero (frozenPrintedEntryRet31 A)

theorem frozenPrintedSameOrlov_inc31 (N : OriginalOrlovEntryNormalization31 U nz) :
    let F := originalOrlovLiteralInverseH031 U nz
    let j := originalOrlovLiteralCokerIso31 U nz N
    F.map (frozenPrintedOrlovLiteralInc31 A) ≫ j.hom.app (frozenPrintedOrlovWholeObj31 A) =
      j.hom.app (frozenPrintedOrlovPartObj31 A) ≫
        literalCokerHZero31 U (Q:=frozenPrintedPartLabel31 A) (T:=frozenPrintedWholeLabel31 A)
          (Table.degreeZero (frozenPrintedEntryInc31 A)) :=
  (originalOrlovLiteralCokerIso31 U nz N).hom.naturality (frozenPrintedOrlovLiteralInc31 A)

theorem frozenPrintedSameOrlov_ret31 (N : OriginalOrlovEntryNormalization31 U nz) :
    let F := originalOrlovLiteralInverseH031 U nz
    let j := originalOrlovLiteralCokerIso31 U nz N
    F.map (frozenPrintedOrlovLiteralRet31 A) ≫ j.hom.app (frozenPrintedOrlovPartObj31 A) =
      j.hom.app (frozenPrintedOrlovWholeObj31 A) ≫
        literalCokerHZero31 U (Q:=frozenPrintedWholeLabel31 A) (T:=frozenPrintedPartLabel31 A)
          (Table.degreeZero (frozenPrintedEntryRet31 A)) :=
  (originalOrlovLiteralCokerIso31 U nz N).hom.naturality (frozenPrintedOrlovLiteralRet31 A)

theorem frozenPrintedSameOrlov_projector31 (N : OriginalOrlovEntryNormalization31 U nz) :
    let F := originalOrlovLiteralInverseH031 U nz
    let H := originalLiteralProjectionFunctor31 U nz
    let j := originalOrlovLiteralCokerIso31 U nz N
    let i := frozenPrintedOrlovLiteralInc31 A
    let p := frozenPrintedOrlovLiteralRet31 A
    F.map (p ≫ i) ≫ j.hom.app (frozenPrintedOrlovWholeObj31 A) =
      j.hom.app (frozenPrintedOrlovWholeObj31 A) ≫ (H.map p ≫ H.map i) := by
  let H := originalLiteralProjectionFunctor31 U nz
  let j := originalOrlovLiteralCokerIso31 U nz N
  let i := frozenPrintedOrlovLiteralInc31 A
  let p := frozenPrintedOrlovLiteralRet31 A
  exact (j.hom.naturality (p ≫ i)).trans
    (congrArg (fun w : H.obj (frozenPrintedOrlovWholeObj31 A) ⟶ H.obj (frozenPrintedOrlovWholeObj31 A) =>
      j.hom.app (frozenPrintedOrlovWholeObj31 A) ≫ w) (H.map_comp p i))

#print axioms frozenPrintedSameOrlov_inc31
#print axioms frozenPrintedSameOrlov_ret31
#print axioms frozenPrintedSameOrlov_projector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
