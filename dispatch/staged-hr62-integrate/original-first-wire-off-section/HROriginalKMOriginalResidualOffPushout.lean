import HROriginalKMOriginalResidualOffSection
import HROriginalKMOriginalFirstWireOffRatio
import Mathlib.Algebra.Category.Ring.Constructions

/-! The recovered residual pivot is the actual entire pullback over
the fixed open (not merely a section): any compatible competing
read is forced on the same p, q, and coefficient generators. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffPushout

open W4Universal HROriginalResidualOffRecover HROriginalResidualOffSection HROriginalFirstWireOffRatio
universe u
variable (K : Type u) [Field K]
variable (r : Fin 5)

local instance offUPBaseRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance offUPPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

private theorem offPivot_read_ext {S : Type u} [CommRing S]
    (l m : EAt K r →+* S) (h : l.comp (oldToResidual K r) = m.comp (oldToResidual K r))
    (a b : S) (ha : l (oldToResidual K r (offPivotAlpha K r)) * a = 1)
    (hb : l (oldToResidual K r (offPivotBeta K r)) * b = 1) :
    l = m := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro g
    change l (eAtCoeff K r g) = m (eAtCoeff K r g)
    have hg := DFunLike.congr_fun h (oldVCoeff K g)
    change l (oldToResidual K r (oldVCoeff K g)) = m (oldToResidual K r (oldVCoeff K g)) at hg
    rwa [oldToResidual_C] at hg
  · intro j
    cases j
    · change l (pAt K r) = m (pAt K r)
      have he := DFunLike.congr_fun h (oldVX K)
      have hc := DFunLike.congr_fun h (offPivotAlpha K r)
      change l (oldToResidual K r (offPivotAlpha K r)) = m (oldToResidual K r (offPivotAlpha K r)) at hc
      change l (oldToResidual K r (oldVX K)) = m (oldToResidual K r (oldVX K)) at he
      rw [offPivotX_reads, map_mul, map_mul, ← hc] at he
      apply wireRightCancelOfInverse ha
      simpa only [mul_comm] using he
    · change l (qAt K r) = m (qAt K r)
      have he := DFunLike.congr_fun h (oldVY K)
      have hc := DFunLike.congr_fun h (offPivotBeta K r)
      change l (oldToResidual K r (offPivotBeta K r)) = m (oldToResidual K r (offPivotBeta K r)) at hc
      change l (oldToResidual K r (oldVY K)) = m (oldToResidual K r (oldVY K)) at he
      rw [offPivotY_reads, map_mul, map_mul, ← hc] at he
      exact wireRightCancelOfInverse hb he

private theorem offPivot_cocone_read {S : Type u} [CommRing S]
    (l : EAt K r →+* S) (g : OffPivotOtherOpen K r →+* S)
    (h : l.comp (oldToResidual K r) = g.comp (offPivotRead K r)) :
    l = g.comp (offPivotSection K r) := by
  have h' : l.comp (oldToResidual K r) = (g.comp (offPivotSection K r)).comp (oldToResidual K r) := by
    rwa [RingHom.comp_assoc, offPivotSection_old]
  have ha : l (oldToResidual K r (offPivotAlpha K r)) * g (offPivotAlphaInv K r) = 1 := by
    have he := DFunLike.congr_fun h (offPivotAlpha K r)
    change l (oldToResidual K r (offPivotAlpha K r)) = g (offPivotRead K r (offPivotAlpha K r)) at he
    rw [he, ← map_mul, offPivotAlphaInv_mul, map_one]
  have hb : l (oldToResidual K r (offPivotBeta K r)) * g (offPivotBetaInv K r) = 1 := by
    have he := DFunLike.congr_fun h (offPivotBeta K r)
    change l (oldToResidual K r (offPivotBeta K r)) = g (offPivotRead K r (offPivotBeta K r)) at he
    rw [he, ← map_mul, offPivotBetaInv_mul, map_one]
  exact offPivot_read_ext K r l (g.comp (offPivotSection K r)) h'
    (g (offPivotAlphaInv K r)) (g (offPivotBetaInv K r)) ha hb

theorem originalResidualOffPivot_isPushout :
    IsPushout (CommRingCat.ofHom (oldToResidual K r)) (CommRingCat.ofHom (offPivotRead K r))
      (CommRingCat.ofHom (offPivotSection K r)) (𝟙 _) := by
  have hw : CommRingCat.ofHom (oldToResidual K r) ≫ CommRingCat.ofHom (offPivotSection K r) =
      CommRingCat.ofHom (offPivotRead K r) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply CommRingCat.hom_ext
    exact offPivotSection_old K r
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk hw (fun s => s.inr) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    have he : s.inl.hom.comp (oldToResidual K r) = s.inr.hom.comp (offPivotRead K r) :=
      congrArg (fun v => v.hom) s.condition
    exact (offPivot_cocone_read K r s.inl.hom s.inr.hom he).symm
  · intro s
    exact Category.id_comp _
  · intro s m _ hr
    rwa [Category.id_comp] at hr

#print axioms originalResidualOffPivot_isPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffPushout
