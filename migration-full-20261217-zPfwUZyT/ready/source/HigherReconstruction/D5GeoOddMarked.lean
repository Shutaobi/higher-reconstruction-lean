import HigherReconstruction.D5GeoOddActions
import HigherReconstruction.GUEven

/-!
These are exactly the natural actions on M → ΩM modulo free maps.
The formula is for any endomorphism and any lift on the chosen free
cover, not just the lifting extracted from a matrix cocycle.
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
set_option maxHeartbeats 190000

namespace Through
def descend {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (x : M →ₗ[R] N) : StableHom R M N := (nulls R M N).mkQ x

theorem descend_apply {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (x : M →ₗ[R] N) :
    descend x=(nulls R M N).mkQ x := rfl
end Through

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]
variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

variable [IsScalarTower K S R]
open Through

open MF
variable {B : Type u} [Ring B] [Algebra K B] (P : F.Even K B)

variable (φ : Stable R M ≃ₐ[K] B)

omit [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]
    [IsScalarTower K S R] in
theorem postcompose_unique {g g' : Module.End R (Fin n → R)} {a a' : Module.End R U.syz}
    (e : U.cover.p.comp g=U.cover.p.comp g')
    (left : g.comp U.cover.i=U.cover.i.comp a) (right : g'.comp U.cover.i=U.cover.i.comp a')
    (w : M →ₗ[R] U.syz) :
    descend (a.comp w)=descend (a'.comp w) := by
  obtain ⟨t,ht⟩ := U.syz_unique e left right
  rw [descend_apply,descend_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  refine ⟨Fin n → R,inferInstance,inferInstance,inferInstance,inferInstance,U.cover.i.comp w,t,?_⟩
  intro v
  exact LinearMap.congr_fun ht (w v)

theorem stable_left (a : Module.End R M) (w : M →ₗ[R] U.syz)
    (g : Module.End R (Fin n → R)) (r : Module.End R U.syz)
    (proj : U.cover.p.comp g=a.comp U.cover.p) (inc : g.comp U.cover.i=U.cover.i.comp r) :
    (U.stableActions ((U.even K).transport φ)).left
        (φ (Ideal.Quotient.mk (freeIdeal R M) a)) (descend w)
      = descend (r.comp w) := by
  obtain ⟨z,rfl⟩ := U.full K a
  obtain ⟨x,rfl⟩ := U.oddAct_onto U.opposite K w
  obtain ⟨g',e,d⟩ := U.syz_lift z
  refine ((((U.even K).transport φ).mixed_left (U.oddClasses U.opposite K) z x).trans
    (U.odd_left U.opposite z x)).trans ?_
  exact U.postcompose_unique (e.trans proj.symm) d inc _

theorem stable_right (w : M →ₗ[R] U.syz) (a : Module.End R M) :
    (U.stableActions ((U.even K).transport φ)).right
        (descend w) (φ (Ideal.Quotient.mk (freeIdeal R M) a))
      = descend (w.comp a) := by
  obtain ⟨z,rfl⟩ := U.full K a
  obtain ⟨x,rfl⟩ := U.oddAct_onto U.opposite K w
  exact (((U.even K).transport φ).mixed_right (U.oddClasses U.opposite K) x z).trans
    (U.odd_right U.opposite x z)


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
