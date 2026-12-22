import HigherReconstruction.DiagonalBRTVRouteIdentZero31
import HigherReconstruction.DiagonalBRTVLiteralFreeLineCoker31
import HigherReconstruction.DiagonalBRTVSYStalkFreeLineContraction31
import HigherReconstruction.DiagonalBRTVRaw

/-!
The original normalization for the literal affine matrix
factorizations supplies a noncircular test of the fixed target's
projection on the free rank-one R-module. Its ordinary representative
is the actual cokernel of the contractible factor (1,F); the given
Orlov.Entry is used on that factor, not merely on a residue mark.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u w

namespace Projection
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {s : Fibre k R F} {S : Singularity k R}
variable (o : Orlov s S (ordinary F))

theorem freeLineProjection_of_OrlovEntry31 (hEntry : o.Entry) (a : Affine F) :
    S.model.dg.ident (S.coh.atModule (SYStalk.FreeLineContraction31.freeLine R)) = 0 := by
  let Q := Z2.freeLineFactor31 F
  let M := SYStalk.FreeLineContraction31.freeLine R
  have hcarry : (o.forward a).carries (S.coh.atModule (s.entryCok Q)) (Z2.freeLineLabel31 F) :=
    hEntry a Q
  have hQ : (ordinary F).model.dg.ident (Z2.freeLineLabel31 F) = 0 :=
    Z2.freeLineLiteral_ident_zero31 (algebraMap k (P k I)) F
  have hCok : S.model.dg.ident (S.coh.atModule (s.entryCok Q)) = 0 :=
    ((o.forward a).carries_ident_zero_iff31 hcarry).mpr hQ
  obtain ⟨m⟩ := S.coh.matching (X:=s.entryCok Q) (Y:=M) (Fibre.freeLineEntryIso31 s)
  exact m.ident_zero_iff31.mp hCok

#print axioms freeLineProjection_of_OrlovEntry31
end Projection

namespace Source
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type w} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}

theorem Raw.freeLineProjection_ident_zero31 (U : Raw A e Z K) (nz : A.potential ≠ 0) :
    U.singular.model.dg.ident
      (U.singular.coh.atModule (SYStalk.FreeLineContraction31.freeLine R)) = 0 :=
  Projection.freeLineProjection_of_OrlovEntry31 U.orlov U.coker (regular_fibre A nz)

#print axioms Raw.freeLineProjection_ident_zero31
end Source
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
