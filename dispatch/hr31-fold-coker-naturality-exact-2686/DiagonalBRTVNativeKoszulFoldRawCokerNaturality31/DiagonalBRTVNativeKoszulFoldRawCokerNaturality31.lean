import HigherReconstruction.DiagonalBRTVFiniteMFFrameCokerNaturality31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawCokerMark31

/-! The actual native and literal frame arrows agree under the chosen
cokernel coordinates in the original Raw S.  This uses the specified
projection on the same ordinary maps, not an arbitrary Orlov route. -/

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
variable {Q T : KoszulBounded31 A.normalized.potential}
variable (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))
variable (hT : ∀ i, Module.Projective (P k I) (T.base.cochain.X i))
set_option maxRecDepth 4800

private abbrev foldFrameCoh31 (Q : KoszulBounded31 A.normalized.potential)
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i)) : Coh R :=
  (Source.presentation A e).entryCok (foldLiteralLabel31 Q hQ).down

private abbrev foldDirectCoh31 (Q : KoszulBounded31 A.normalized.potential)
    (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i)) : Coh R :=
  (Source.presentation A e).finiteMFCokR31 (foldTotalFiniteMF31 Q hQ)

def foldOriginalCokCoordArrow31 :
    U.singular.model.dg.Hom (foldOriginalMark31 U Q hQ) (foldOriginalDirectCokMark31 U Q hQ) 0 :=
  U.singular.coh.fromMap (M:=foldFrameCoh31 (e:=e) Q hQ) (N:=foldDirectCoh31 (e:=e) Q hQ)
    ((Source.presentation A e).framedPowerSeriesCokCoordR31 (foldTotalFiniteMF31 Q hQ)).toLinearMap

def foldOriginalDirectCokArrow31 (f : Q ⟶ T) :
    U.singular.model.dg.Hom
      (foldOriginalDirectCokMark31 U Q hQ) (foldOriginalDirectCokMark31 U T hT) 0 :=
  U.singular.coh.fromMap (M:=foldDirectCoh31 (e:=e) Q hQ) (N:=foldDirectCoh31 (e:=e) T hT)
    ((Source.presentation A e).nativeCokRMap31
      (Q:=foldTotalFiniteMF31 Q hQ) (T:=foldTotalFiniteMF31 T hT)
      (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
      (foldParityRangeMap_d31 f 1 0 (by decide)).symm)

theorem foldOriginalCokCoordArrow_invertible31 :
    U.singular.model.dg.Invertible (foldOriginalCokCoordArrow31 U hQ) := by
  let p := U.singular.coh
  let M := foldFrameCoh31 (e:=e) Q hQ
  let N := foldDirectCoh31 (e:=e) Q hQ
  let a : M.M ≃ₗ[R] N.M :=
    (Source.presentation A e).framedPowerSeriesCokCoordR31 (foldTotalFiniteMF31 Q hQ)
  refine ⟨p.fromMap (M:=N) (N:=M) a.symm.toLinearMap,?_,?_⟩
  · change U.singular.model.dg.comp (zero_add (0:ℤ))
      (p.fromMap (M:=N) (N:=M) a.symm.toLinearMap)
      (p.fromMap (M:=M) (N:=N) a.toLinearMap) = U.singular.model.dg.ident (p.atModule M)
    rw [← p.mul,show a.symm.toLinearMap.comp a.toLinearMap = LinearMap.id from
      LinearMap.ext a.symm_apply_apply,p.one]
  · change U.singular.model.dg.comp (zero_add (0:ℤ))
      (p.fromMap (M:=M) (N:=N) a.toLinearMap)
      (p.fromMap (M:=N) (N:=M) a.symm.toLinearMap) = U.singular.model.dg.ident (p.atModule N)
    rw [← p.mul,show a.toLinearMap.comp a.symm.toLinearMap = LinearMap.id from
      LinearMap.ext a.apply_symm_apply,p.one]

include nz

theorem foldOriginalDirectCok_natural31 (f : Q ⟶ T) :
    U.singular.model.dg.comp (zero_add (0:ℤ))
      (foldOriginalCokCoordArrow31 U hT) (foldOriginalHZero31 U hQ hT f) =
    U.singular.model.dg.comp (zero_add (0:ℤ))
      (foldOriginalDirectCokArrow31 U hQ hT f) (foldOriginalCokCoordArrow31 U hQ) := by
  let p := U.singular.coh
  let s := Source.presentation A e
  let X := foldFrameCoh31 (e:=e) Q hQ
  let Y := foldFrameCoh31 (e:=e) T hT
  let X' := foldDirectCoh31 (e:=e) Q hQ
  let Y' := foldDirectCoh31 (e:=e) T hT
  let i : X.M →ₗ[R] X'.M := (s.framedPowerSeriesCokCoordR31 (foldTotalFiniteMF31 Q hQ)).toLinearMap
  let j : Y.M →ₗ[R] Y'.M := (s.framedPowerSeriesCokCoordR31 (foldTotalFiniteMF31 T hT)).toLinearMap
  let l : X.M →ₗ[R] Y.M := s.onLiteralClosedCoker31 (foldLiteralClosed31 hQ hT f)
  let r : X'.M →ₗ[R] Y'.M :=
    s.nativeCokRMap31 (Q:=foldTotalFiniteMF31 Q hQ) (T:=foldTotalFiniteMF31 T hT)
      (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
      (foldParityRangeMap_d31 f 1 0 (by decide)).symm
  have h : j.comp l = r.comp i :=
    s.framedPowerSeriesCokCoordR_natural31
      (Q:=foldTotalFiniteMF31 Q hQ) (T:=foldTotalFiniteMF31 T hT)
      (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
      (foldParityRangeMap_d31 f 0 1 (by decide)).symm
      (foldParityRangeMap_d31 f 1 0 (by decide)).symm
  rw [foldOriginalHZero_read31 U nz]
  exact (p.mul (M:=X) (N:=Y) (T:=Y') l j).symm.trans
    ((congrArg (p.fromMap (M:=X) (N:=Y')) h).trans (p.mul (M:=X) (N:=X') (T:=Y') i r))

#print axioms foldOriginalCokCoordArrow31
#print axioms foldOriginalCokCoordArrow_invertible31
#print axioms foldOriginalDirectCok_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
