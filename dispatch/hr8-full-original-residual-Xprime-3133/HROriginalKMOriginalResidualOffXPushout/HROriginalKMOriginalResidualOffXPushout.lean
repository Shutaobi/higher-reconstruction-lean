import HROriginalKMOriginalResidualOffX
import HROriginalKMOriginalFirstWireOffRatio
import Mathlib.Algebra.Category.Ring.Constructions

/-! Actual universal property of the first pivot on D(X′).
Any cocone reads p=X′/(-2), then q from pq=ℓ. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffXPushout

open W4Universal HROriginalResidualOffRecover HROriginalResidualAffRead
open HROriginalResidualOffX HROriginalFirstWireOffRatio
universe u
variable (K : Type u) [Field K] [CharZero K]
local notation "r" => (0 : Fin 5)
local instance offXPushOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance offXPushPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

theorem originalOffXP_unit :
    originalOffXP K * (originalOffXRead K (offPivotAlpha K r) * originalOffXInv K) = 1 := by
  have ha : originalOffXRead K (offPivotAlpha K r) * originalOffXRead K (originalOffXAlphaInv K) = 1 := by
    rw [← map_mul, originalOffX_alpha_unit, map_one]
  unfold originalOffXP
  calc
    _ = (originalOffXRead K (offPivotAlpha K r) * originalOffXRead K (originalOffXAlphaInv K)) *
        (originalOffXRead K (oldVX K) * originalOffXInv K) := by ac_rfl
    _ = _ := by rw [ha, originalOffX_unit, mul_one]

private theorem originalOffX_cocone_read {S : Type u} [CommRing S]
    (l : EAt K r →+* S) (g : OriginalOffX K →+* S)
    (h : l.comp (oldToResidual K r) = g.comp (originalOffXRead K)) :
    l = g.comp (originalOffXSection K) := by
  let m := g.comp (originalOffXSection K)
  have hc (a : Cartan K) : l (eAtCoeff K r a) = m (eAtCoeff K r a) := by
    have he := DFunLike.congr_fun h (oldVCoeff K a)
    change l (oldToResidual K r (oldVCoeff K a)) = g (originalOffXRead K (oldVCoeff K a)) at he
    rw [oldToResidual_C] at he
    change l (eAtCoeff K r a) = g (originalOffXSection K (eAtCoeff K r a))
    rwa [originalOffXSection_C]
  have hα : l (oldToResidual K r (offPivotAlpha K r)) = g (originalOffXRead K (offPivotAlpha K r)) :=
    DFunLike.congr_fun h (offPivotAlpha K r)
  have hαp : g (originalOffXRead K (offPivotAlpha K r)) * l (pAt K r) = g (originalOffXRead K (oldVX K)) := by
    have he := DFunLike.congr_fun h (oldVX K)
    change l (oldToResidual K r (oldVX K)) = g (originalOffXRead K (oldVX K)) at he
    rwa [offPivotX_reads, map_mul, hα] at he
  have hαu : g (originalOffXRead K (offPivotAlpha K r)) *
      g (originalOffXRead K (originalOffXAlphaInv K)) = 1 := by
    rw [← map_mul, ← map_mul, originalOffX_alpha_unit, map_one, map_one]
  have hp₀ : l (pAt K r) = g (originalOffXP K) := by
    calc
      _ = l (pAt K r) * 1 := (mul_one _).symm
      _ = l (pAt K r) * (g (originalOffXRead K (offPivotAlpha K r)) *
          g (originalOffXRead K (originalOffXAlphaInv K))) := by rw [hαu]
      _ = (g (originalOffXRead K (offPivotAlpha K r)) * l (pAt K r)) *
          g (originalOffXRead K (originalOffXAlphaInv K)) := by ac_rfl
      _ = _ := by rw [hαp, originalOffXP, map_mul]
  have hp : l (pAt K r) = m (pAt K r) := by
    change l (pAt K r) = g (originalOffXSection K (pAt K r))
    rwa [originalOffXSection_P]
  have hpinv : l (pAt K r) * g (originalOffXRead K (offPivotAlpha K r) * originalOffXInv K) = 1 := by
    rw [hp₀, ← map_mul, originalOffXP_unit, map_one]
  refine residualAffineRead_ext K r l m hc hp ?_
  apply wireRightCancelOfInverse hpinv
  calc
    _ = l (pAt K r * qAt K r) := by rw [map_mul, mul_comm]
    _ = l (eAtCoeff K r (ell K r)) := congrArg l (universal_residual_pq K r)
    _ = m (eAtCoeff K r (ell K r)) := hc _
    _ = m (pAt K r * qAt K r) := congrArg m (universal_residual_pq K r).symm
    _ = _ := by rw [map_mul, ← hp, mul_comm]

theorem originalResidualOffX_isPushout :
    IsPushout (CommRingCat.ofHom (oldToResidual K r)) (CommRingCat.ofHom (originalOffXRead K))
      (CommRingCat.ofHom (originalOffXSection K)) (𝟙 _) := by
  have hw : CommRingCat.ofHom (oldToResidual K r) ≫ CommRingCat.ofHom (originalOffXSection K) =
      CommRingCat.ofHom (originalOffXRead K) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply CommRingCat.hom_ext
    exact originalOffXSection_old K
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk hw (fun s => s.inr) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    have he : s.inl.hom.comp (oldToResidual K r) = s.inr.hom.comp (originalOffXRead K) :=
      congrArg (fun v => v.hom) s.condition
    exact (originalOffX_cocone_read K s.inl.hom s.inr.hom he).symm
  · intro s
    exact Category.id_comp _
  · intro s m _ hr
    rwa [Category.id_comp] at hr

#print axioms originalOffXP_unit
#print axioms originalResidualOffX_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffXPushout
