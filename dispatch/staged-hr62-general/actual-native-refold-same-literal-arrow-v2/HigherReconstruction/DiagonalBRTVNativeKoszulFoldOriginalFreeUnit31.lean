import HigherReconstruction.DiagonalBRTVActualLiteralRefoldCok31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawHZero31
import HigherReconstruction.DiagonalBRTVOriginalProjectiveStalk31
import HigherReconstruction.DiagonalBRTVLiteralFreeLineCoker31

/-! A first literal K-perfect generator test on the original model.
The two-term free-line Koszul object (d₁=F, h=1) has Fold cokernel
genuinely R. This checks that generator, not the whole thick closure. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4900

private abbrev literalKFreeUnit31 (F : P k I) := literalKoszulObj31 (Z2.freeLineLabel31 F)
variable (hK : ∀ i, Module.Projective (P k I) ((literalKFreeUnit31 A.normalized.potential).base.cochain.X i))

def foldKFreeUnitCoh31 : Coh R :=
  (Source.presentation A e).entryCok
    (foldLiteralLabel31 (literalKFreeUnit31 A.normalized.potential) hK).down

def foldKFreeUnitCokEquiv31 : (foldKFreeUnitCoh31 (e:=e) hK).M ≃ₗ[R] R :=
  let s := Source.presentation A e
  let Q := Z2.freeLineLabel31 A.normalized.potential
  let E := foldTotalFiniteMF31 (literalKFreeUnit31 A.normalized.potential) hK
  ((s.framedPowerSeriesCokR31 E).trans (s.literalRefoldCokR31 Q hK)).trans s.freeLineEntryIso31

include nz

theorem foldKFreeUnit_ident_zero31 :
    U.singular.model.dg.ident (foldOriginalMark31 U (literalKFreeUnit31 A.normalized.potential) hK) = 0 := by
  let M := foldKFreeUnitCoh31 (e:=e) hK
  let a := foldKFreeUnitCokEquiv31 (e:=e) hK
  letI : Module.Projective R M.M := Module.Projective.of_split a.toLinearMap a.symm.toLinearMap
    (LinearMap.ext a.symm_apply_apply)
  exact U.projectiveStalk_ident_zero31 nz M

theorem foldKFreeUnit_originalPrimitive31 :
    ∃ h : (U.singular.model.dg.hom (foldOriginalMark31 U (literalKFreeUnit31 A.normalized.potential) hK)
        (foldOriginalMark31 U (literalKFreeUnit31 A.normalized.potential) hK)).X (-1),
      (U.singular.model.dg.hom (foldOriginalMark31 U (literalKFreeUnit31 A.normalized.potential) hK)
          (foldOriginalMark31 U (literalKFreeUnit31 A.normalized.potential) hK)).d (-1) h =
        U.singular.model.dg.id (foldOriginalMark31 U (literalKFreeUnit31 A.normalized.potential) hK) := by
  let M := foldKFreeUnitCoh31 (e:=e) hK
  let a := foldKFreeUnitCokEquiv31 (e:=e) hK
  letI : Module.Projective R M.M := Module.Projective.of_split a.toLinearMap a.symm.toLinearMap
    (LinearMap.ext a.symm_apply_apply)
  exact U.projectiveStalk_target_primitive_exists31 nz M

#print axioms foldKFreeUnitCokEquiv31
#print axioms foldKFreeUnit_ident_zero31
#print axioms foldKFreeUnit_originalPrimitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
