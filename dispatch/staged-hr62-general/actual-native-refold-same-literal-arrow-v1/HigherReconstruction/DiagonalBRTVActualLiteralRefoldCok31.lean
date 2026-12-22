import HigherReconstruction.DiagonalBRTVActualLiteralFoldTwoTermD31
import HigherReconstruction.DiagonalBRTVFiniteMFFrameCokerNaturality31

/-! Refolding the already specified literal two-term K object and its
strict map gives back the same literal cokernel arrow. The comparison
is a natural isomorphism over the original actual quotient R. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open Z2.FiniteMF
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4800

def literalRefoldCok31 (Q : Z2.Label F)
    (hQ : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i)) :
    nativeCok31 (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ) ≃ₗ[P k I] Q.down.cok :=
  Submodule.Quotient.equiv _ _ (literalFoldEven31 Q) (by
    erw [← LinearMap.range_comp]
    refine (congrArg LinearMap.range
      (show (literalFoldEven31 Q).toLinearMap.comp
            (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ).d₁ =
          Q.down.d₁.comp (literalFoldOdd31 Q).toLinearMap from LinearMap.ext (literalFoldEven_d₁31 Q))).trans ?_
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))

theorem literalRefoldCok_mk31 (Q : Z2.Label F)
    (hQ : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i))
    (z : foldParityRange31 (literalKoszulObj31 Q) 0) :
    literalRefoldCok31 Q hQ ((LinearMap.range (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ).d₁).mkQ z) =
      (LinearMap.range Q.down.d₁).mkQ (literalFoldEven31 Q z) :=
  rfl

variable {Q T : Z2.Label F}
variable (hQ : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i))
variable (hT : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 T).base.cochain.X i))
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)

def literalRefoldNativeMap31 :
    nativeCok31 (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ) →ₗ[P k I]
      nativeCok31 (foldTotalFiniteMF31 (literalKoszulObj31 T) hT) :=
  nativeCokMap31 (Q:=foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ)
    (T:=foldTotalFiniteMF31 (literalKoszulObj31 T) hT)
    (foldParityRangeMap31 (literalKoszulStrictHom31 x) 0) (foldParityRangeMap31 (literalKoszulStrictHom31 x) 1)
    (foldParityRangeMap_d31 (literalKoszulStrictHom31 x) 1 0 (by decide)).symm

theorem literalRefoldCok_natural31 :
    (literalRefoldCok31 T hT).toLinearMap.comp (literalRefoldNativeMap31 hQ hT x) =
      (Z2.literalClosedToCoker31 (algebraMap k (P k I)) x).comp (literalRefoldCok31 Q hQ).toLinearMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ :=
    (LinearMap.range (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ).d₁).mkQ_surjective z
  change literalRefoldCok31 T hT
    ((LinearMap.range (foldTotalFiniteMF31 (literalKoszulObj31 T) hT).d₁).mkQ
      (foldParityRangeMap31 (literalKoszulStrictHom31 x) 0 w)) =
      Z2.literalClosedToCoker31 (algebraMap k (P k I)) x
        (literalRefoldCok31 Q hQ
          ((LinearMap.range (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ).d₁).mkQ w))
  rw [literalRefoldCok_mk31,literalRefoldCok_mk31,Z2.literalClosedToCoker_mk31]
  exact congrArg ((LinearMap.range T.down.d₁).mkQ) (literalFoldEven_map31 x w)

namespace Fibre
variable {R : Type u} [CommRing R] [Algebra k R] [Fintype I]
variable (s : Fibre k R F)

def literalRefoldCokR31 (Q : Z2.Label F)
    (hQ : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i)) :
    (s.finiteMFCokR31 (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ)).M ≃ₗ[R]
      (s.entryCok Q.down).M :=
  LinearEquiv.ofBijective
    (s.descendMap (nativeCok_killed31 (foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ))
      Q.down.killed (literalRefoldCok31 Q hQ).toLinearMap) (literalRefoldCok31 Q hQ).bijective

theorem literalRefoldCokR_natural31 :
    (literalRefoldCokR31 s T hT).toLinearMap.comp (s.nativeCokRMap31
      (Q:=foldTotalFiniteMF31 (literalKoszulObj31 Q) hQ)
      (T:=foldTotalFiniteMF31 (literalKoszulObj31 T) hT)
      (foldParityRangeMap31 (literalKoszulStrictHom31 x) 0) (foldParityRangeMap31 (literalKoszulStrictHom31 x) 1)
      (foldParityRangeMap_d31 (literalKoszulStrictHom31 x) 1 0 (by decide)).symm) =
      (s.onLiteralClosedCoker31 x).comp (literalRefoldCokR31 s Q hQ).toLinearMap :=
  LinearMap.ext fun z => LinearMap.congr_fun (literalRefoldCok_natural31 hQ hT x) z

#print axioms literalRefoldCokR31
#print axioms literalRefoldCokR_natural31
end Fibre
#print axioms literalRefoldCok31
#print axioms literalRefoldCok_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
