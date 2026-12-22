import HigherReconstruction.D5GeoOddActions

/-! Equivariance in both variables through the selected dg comparison. -/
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

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
open MF
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

variable {B : Type u} [Ring B] [Algebra K B]
    {A L : AlgebraDG K} (P : F.Even K B) (g : Graded (Roll.L K F) L)

omit [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] in
theorem foldedStable_left (a : B)
    (x : ((g.period (Roll.period K F)).folded (g.mark (Roll.mark P))).B) :
    U.foldedStable P g (((g.period (Roll.period K F)).folded (g.mark (Roll.mark P))).L a x) =
    (U.stableActions P).left a (U.foldedStable P g x) := by
  obtain ⟨z,rfl⟩ := P.classes.onto a
  obtain ⟨w,rfl⟩ := (Roll.models P g).odd.onto x
  rw [stableActions,U.foldedStable_apply,P.mixed_left,← Roll.models_even P g,
    ← (Roll.models P g).prodEU,U.foldedStable_apply]

omit [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] in
theorem foldedStable_right
    (x : ((g.period (Roll.period K F)).folded (g.mark (Roll.mark P))).B) (a : B) :
    U.foldedStable P g (((g.period (Roll.period K F)).folded (g.mark (Roll.mark P))).D a x) =
    (U.stableActions P).right (U.foldedStable P g x) a := by
  obtain ⟨z,rfl⟩ := P.classes.onto a
  obtain ⟨w,rfl⟩ := (Roll.models P g).odd.onto x
  rw [stableActions,U.foldedStable_apply,P.mixed_right,← Roll.models_even P g,
    ← (Roll.models P g).prodUE,U.foldedStable_apply]

variable (b : Booth A L)

omit [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] in
theorem toStable_left (a : B) (x : H A (-1)) :
    U.toStable P g b (multiply ((Along.source b (g.mark (Roll.mark P))).label.symm a) x rfl) =
      (U.stableActions P).left a (U.toStable P g b x) := by
  rw [toStable,LinearEquiv.trans_apply,LinearEquiv.trans_apply,Along.odd_left,U.foldedStable_left]

omit [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] in
theorem toStable_right (x : H A (-1)) (a : B) :
    U.toStable P g b (multiply x ((Along.source b (g.mark (Roll.mark P))).label.symm a) rfl) =
      (U.stableActions P).right (U.toStable P g b x) a := by
  rw [toStable,LinearEquiv.trans_apply,LinearEquiv.trans_apply,Along.odd_right,U.foldedStable_right]

theorem toExt_left (a : B) (x : H A (-1)) :
    U.toExt P g b (multiply ((Along.source b (g.mark (Roll.mark P))).label.symm a) x rfl) =
      (U.extActions P).left a (U.toExt P g b x) := by
  apply (U.extStable (K:=K)).injective
  rw [U.extStable_L,← U.toStable_ext,← U.toStable_ext,U.toStable_left]

theorem toExt_right (x : H A (-1)) (a : B) :
    U.toExt P g b (multiply x ((Along.source b (g.mark (Roll.mark P))).label.symm a) rfl) =
      (U.extActions P).right (U.toExt P g b x) a := by
  apply (U.extStable (K:=K)).injective
  rw [U.extStable_R,← U.toStable_ext,← U.toStable_ext,U.toStable_right]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
