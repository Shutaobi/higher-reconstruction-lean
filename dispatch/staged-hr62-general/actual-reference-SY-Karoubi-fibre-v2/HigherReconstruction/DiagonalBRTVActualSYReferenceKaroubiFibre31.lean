import HigherReconstruction.DiagonalBRTVHZeroKaroubiTransfer31
import HigherReconstruction.DiagonalBRTVActualNamedClassicalFixedRaw31

/-! BRTV uses the idempotent-completed dg singularity category, while
CW Cor. 9.3 starts with the finite native quotient. On the actual
normalized complete-local fibre, their completion distinction does
not add objects to the actual SY model: use the proved same literal
Σ and original matrix idempotent splitting, not the desired dg
comparison. An actual dg embedding in the specified split hull is
still required. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
set_option maxRecDepth 4300

omit [IsLocalRing R] in
theorem actualSYReference_karoubi_from_fixedCoker31
    (hEq : (actualFixedSourceCokerFunctor31 A e nz).IsEquivalence) :
    Table.Karoubi.closed (actualSYReferenceSingularity31 k (R:=R)).model.dg :=
  Table.Karoubi.closed_of_originalHZeroEquiv31
    (actualSYLiteralCokerEquiv31 k (I:=I) (R:=R) (F:=A.normalized.potential)
      (Source.presentation A e) (Source.regular_fibre A nz) hEq)
    (Source.ordinary_complete A)

include nz in
theorem actualSYReference_karoubi_from_namedCoker31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k (Source.presentation A e))
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k (Source.presentation A e)) :
    Table.Karoubi.closed (actualSYReferenceSingularity31 k (R:=R)).model.dg :=
  actualSYReference_karoubi_from_fixedCoker31 A e nz
    (actualNamedClassicalFixedCokerEquiv31 A e nz hCW hObj hMap)

def actualSYReference_quasiEquivalenceToSplitHull31
    (hEq : (actualFixedSourceCokerFunctor31 A e nz).IsEquivalence)
    (T : PointRecovery.Morita.Category.{u,u,u+1} k)
    (F : (actualSYReferenceSingularity31 k (R:=R)).model.dg.Embedding T.dg)
    (dense : ∀ y, ∃ x, T.dg.Split y (F.obj x)) :
    QuasiEquivalence (actualSYReferenceSingularity31 k (R:=R)).model T :=
  Table.Karoubi.equivalence F (actualSYReference_karoubi_from_fixedCoker31 A e nz hEq) dense

#print axioms actualSYReference_karoubi_from_fixedCoker31
#print axioms actualSYReference_karoubi_from_namedCoker31
#print axioms actualSYReference_quasiEquivalenceToSplitHull31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
