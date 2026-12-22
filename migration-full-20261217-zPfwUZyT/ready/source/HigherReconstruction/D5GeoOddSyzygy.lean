import HigherReconstruction.D5GeoOddExt

/-!
The rotation of an even cocycle is exactly a lift of the same
endomorphism to the first syzygy. Different choices of a free lift
make no difference in the displayed Ext cokernel.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]

theorem syzMap_val (v : Fin m → S) :
    U.cover.i (U.opposite.e.p v)=h.reduced n (F.d₁ v) := U.dual.aa v

theorem syz_lift (z : F.ZE K) :
    ∃ g : Module.End R (Fin n → R),
      U.cover.p.comp g=(U.act z).comp U.cover.p ∧
      g.comp U.cover.i=U.cover.i.comp (U.opposite.act (rotate z)) := by
  obtain ⟨g,hg⟩ := h.down ((h.reduced n).comp z.val.1)
  have eq (v : Fin n → S) : g (h.reduced n v)=h.reduced n (z.val.1 v) := hg v
  refine ⟨g,LinearMap.ext fun v => ?_,LinearMap.ext fun v => ?_⟩
  · obtain ⟨w,rfl⟩ := h.surj n v
    change U.dual.p (g (h.reduced n w))=U.act z (U.dual.p (h.reduced n w))
    rw [eq,U.dual.pp,U.dual.pp,U.act_on]
  · obtain ⟨w,rfl⟩ := U.opposite.e.onto v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,U.opposite.act_on,syzMap_val,syzMap_val,eq,
      ← commute]
    rfl

theorem syz_unique {g g' : Module.End R (Fin n → R)} {a a' : Module.End R U.syz}
    (e : U.cover.p.comp g=U.cover.p.comp g')
    (left : g.comp U.cover.i=U.cover.i.comp a) (right : g'.comp U.cover.i=U.cover.i.comp a') :
    ∃ t : (Fin n → R) →ₗ[R] U.syz, t.comp U.cover.i=a-a' := by
  obtain ⟨t,ht⟩ := U.cover.factor (g-g') (fun v => by
    rw [LinearMap.sub_apply,map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun e v))
  refine ⟨t,LinearMap.ext fun x => U.cover.inj ?_⟩
  rw [LinearMap.comp_apply,ht,LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
  exact congrArg₂ (· - ·) (LinearMap.congr_fun left x) (LinearMap.congr_fun right x)

theorem precompose_unique {g g' : Module.End R (Fin n → R)} {a a' : Module.End R U.syz}
    (e : U.cover.p.comp g=U.cover.p.comp g')
    (left : g.comp U.cover.i=U.cover.i.comp a) (right : g'.comp U.cover.i=U.cover.i.comp a')
    (f : U.syz →ₗ[R] M) : U.part (f.comp a)=U.part (f.comp a') := by
  obtain ⟨t,ht⟩ := U.syz_unique e left right
  rw [← sub_eq_zero,← map_sub,U.part_zero]
  exact ⟨f.comp t,by rw [LinearMap.comp_assoc,ht,LinearMap.comp_sub]⟩


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
