import HigherReconstruction.D5GeoOddActions
import HigherReconstruction.GUEven

/-!
On the Ext cokernel, postcomposition is ordinary, and precomposition
uses any compatible lift on the fixed finite free presentation.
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
variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

variable [IsScalarTower K S R]
open Through

open MF
variable {B : Type u} [Ring B] [Algebra K B] (P : F.Even K B)

variable (φ : Stable R M ≃ₐ[K] B)

omit [IsScalarTower K S R] in
theorem ext_left_marked (a : Module.End R M) (w : U.syz →ₗ[R] M) :
    (U.extActions ((U.even K).transport φ)).left
        (φ (Ideal.Quotient.mk (freeIdeal R M) a)) (U.part w) = U.part (a.comp w) := by
  obtain ⟨z,rfl⟩ := U.full K a
  obtain ⟨x,rfl⟩ := U.opposite.oddAct_onto U K w
  exact (((U.even K).transport φ).mixed_left (U.extClasses K) z (F.turn.switchOdd x)).trans
    (U.ext_left z (F.turn.switchOdd x))

omit [IsScalarTower K S R] in
theorem ext_right_marked (w : U.syz →ₗ[R] M) (a : Module.End R M)
    (g : Module.End R (Fin n → R)) (r : Module.End R U.syz)
    (proj : U.cover.p.comp g=a.comp U.cover.p) (inc : g.comp U.cover.i=U.cover.i.comp r) :
    (U.extActions ((U.even K).transport φ)).right
        (U.part w) (φ (Ideal.Quotient.mk (freeIdeal R M) a)) = U.part (w.comp r) := by
  obtain ⟨z,rfl⟩ := U.full K a
  obtain ⟨x,rfl⟩ := U.opposite.oddAct_onto U K w
  obtain ⟨g',e,d⟩ := U.syz_lift z
  refine ((((U.even K).transport φ).mixed_right (U.extClasses K) (F.turn.switchOdd x) z).trans
    (U.ext_right (F.turn.switchOdd x) z)).trans ?_
  exact U.precompose_unique (e.trans proj.symm) d inc _


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
