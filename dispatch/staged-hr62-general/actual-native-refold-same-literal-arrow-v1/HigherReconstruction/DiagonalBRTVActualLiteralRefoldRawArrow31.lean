import HigherReconstruction.DiagonalBRTVActualLiteralRefoldCok31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawCokerNaturality31

/-! Raw S.H⁰ reads the same original literal coker arrow after actual
two-term Koszul refolding, with an explicit ordinary comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31 CategoryTheory
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
variable {Q T : Z2.Label A.normalized.potential}
variable (hQ : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i))
variable (hT : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 T).base.cochain.X i))
set_option maxRecDepth 4900

def literalRefoldRawArrow31 :
    U.singular.model.dg.Hom (foldOriginalDirectCokMark31 U (literalKoszulObj31 Q) hQ)
      (U.singular.coh.atModule ((Source.presentation A e).entryCok Q.down)) 0 :=
  U.singular.coh.fromMap
    (M:=(Source.presentation A e).finiteMFCokR31 (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ))
    (N:=(Source.presentation A e).entryCok Q.down)
    ((Source.presentation A e).literalRefoldCokR31 Q hQ).toLinearMap

include nz

theorem literalRefoldRawArrow_natural31
    (x : (Z2.literal (algebraMap k (P k I)) A.normalized.potential).dg.ZMap Q T 0) :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (literalRefoldRawArrow31 U hT)
      (foldOriginalDirectCokArrow31 U hQ hT (literalKoszulStrictHom31 x)) =
    U.singular.model.dg.comp (zero_add (0:ℤ)) (literalCokerHZero31 U (Table.degreeZero x))
      (literalRefoldRawArrow31 U hQ) := by
  let s := Source.presentation A e
  let p := U.singular.coh
  let X := s.finiteMFCokR31 (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ)
  let Y := s.finiteMFCokR31 (foldTotalFiniteMF31 (literalKoszulObj31 T) hT)
  let X' := s.entryCok Q.down
  let Y' := s.entryCok T.down
  let i : X.M →ₗ[R] X'.M := (s.literalRefoldCokR31 Q hQ).toLinearMap
  let j : Y.M →ₗ[R] Y'.M := (s.literalRefoldCokR31 T hT).toLinearMap
  let g := literalKoszulStrictHom31 x
  let l : X.M →ₗ[R] Y.M :=
    s.nativeCokRMap31 (Q:=foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ)
      (T:=foldTotalFiniteMF31 (literalKoszulObj31 T) hT)
      (foldParityRangeMap31 g 0) (foldParityRangeMap31 g 1)
      (foldParityRangeMap_d31 g 1 0 (by decide)).symm
  let r : X'.M →ₗ[R] Y'.M := s.onLiteralClosedCoker31 x
  have h : j.comp l = r.comp i := s.literalRefoldCokR_natural31 hQ hT x
  rw [literalCokerHZero_cls31 U nz]
  exact (p.mul (M:=X) (N:=Y) (T:=Y') l j).symm.trans
    ((congrArg (p.fromMap (M:=X) (N:=Y')) h).trans (p.mul (M:=X) (N:=X') (T:=Y') i r))

#print axioms literalRefoldRawArrow31
#print axioms literalRefoldRawArrow_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
