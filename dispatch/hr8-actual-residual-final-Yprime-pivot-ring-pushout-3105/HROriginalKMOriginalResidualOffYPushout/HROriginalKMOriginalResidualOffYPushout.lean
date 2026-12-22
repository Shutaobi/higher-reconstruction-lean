import HROriginalKMOriginalResidualOffY
import HROriginalKMOriginalFirstWireOffRatio
import Mathlib.Algebra.Category.Ring.Constructions

/-! The last original pivot over D(Y′) is the actual pullback, not
just a section: the old Y′ fixes q, its inverse fixes p from pq=ℓ,
and the remaining generators are exactly the old coefficients. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffYPushout

open W4Universal HROriginalResidualOffRecover HROriginalResidualAffRead
open HROriginalResidualOffY HROriginalFirstWireOffRatio
universe u
variable (K : Type u) [Field K]
local notation "r" => (4 : Fin 5)

local instance offYPushOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance offYPushPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

theorem lastPivot_oldY_reads_q :
    oldToResidual K r (oldVY K) = qAt K r := by
  rw [offPivotY_reads, originalOffY_beta, map_one, mul_one]

private theorem originalOffY_cocone_read {S : Type u} [CommRing S]
    (l : EAt K r →+* S) (g : OriginalOffY K →+* S)
    (h : l.comp (oldToResidual K r) = g.comp (originalOffYRead K)) :
    l = g.comp (originalOffYSection K) := by
  let m := g.comp (originalOffYSection K)
  have hc (a : Cartan K) : l (eAtCoeff K r a) = m (eAtCoeff K r a) := by
    have he := DFunLike.congr_fun h (oldVCoeff K a)
    change l (oldToResidual K r (oldVCoeff K a)) = g (originalOffYRead K (oldVCoeff K a)) at he
    rw [oldToResidual_C] at he
    change l (eAtCoeff K r a) = g (originalOffYSection K (eAtCoeff K r a))
    rwa [originalOffYSection_C]
  have hq₀ : l (qAt K r) = g (originalOffYRead K (oldVY K)) := by
    have he := DFunLike.congr_fun h (oldVY K)
    change l (oldToResidual K r (oldVY K)) = g (originalOffYRead K (oldVY K)) at he
    rwa [lastPivot_oldY_reads_q] at he
  have hq : l (qAt K r) = m (qAt K r) := by
    change l (qAt K r) = g (originalOffYSection K (qAt K r))
    rw [originalOffYSection_Q]
    exact hq₀
  have hqInv : l (qAt K r) * g (originalOffYInv K) = 1 := by
    rw [hq₀, ← map_mul, originalOffY_unit, map_one]
  refine residualAffineRead_ext K r l m hc ?_ hq
  apply wireRightCancelOfInverse hqInv
  calc
    _ = l (pAt K r * qAt K r) := (map_mul l _ _).symm
    _ = l (eAtCoeff K r (ell K r)) := congrArg l (universal_residual_pq K r)
    _ = m (eAtCoeff K r (ell K r)) := hc _
    _ = m (pAt K r * qAt K r) := congrArg m (universal_residual_pq K r).symm
    _ = _ := by rw [map_mul, ← hq]

theorem originalResidualOffY_isPushout :
    IsPushout (CommRingCat.ofHom (oldToResidual K r)) (CommRingCat.ofHom (originalOffYRead K))
      (CommRingCat.ofHom (originalOffYSection K)) (𝟙 _) := by
  have hw : CommRingCat.ofHom (oldToResidual K r) ≫ CommRingCat.ofHom (originalOffYSection K) =
      CommRingCat.ofHom (originalOffYRead K) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply CommRingCat.hom_ext
    exact originalOffYSection_old K
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk hw (fun s => s.inr) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    have he : s.inl.hom.comp (oldToResidual K r) = s.inr.hom.comp (originalOffYRead K) :=
      congrArg (fun v => v.hom) s.condition
    exact (originalOffY_cocone_read K s.inl.hom s.inr.hom he).symm
  · intro s
    exact Category.id_comp _
  · intro s m _ hr
    rwa [Category.id_comp] at hr

#print axioms lastPivot_oldY_reads_q
#print axioms originalResidualOffY_isPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffYPushout
