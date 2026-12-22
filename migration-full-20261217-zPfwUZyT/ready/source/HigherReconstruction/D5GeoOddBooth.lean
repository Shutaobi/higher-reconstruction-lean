import HigherReconstruction.D5GeoOddComparison

/-!
The actual Booth comparison and the specified degree-two period
give the isomorphism in the first line of §5.2. On morphisms the
description uses both components of the same odd representative.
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

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
open MF
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

variable {B : Type u} [Ring B] [Algebra K B]
    {A L : AlgebraDG K} (P : F.Even K B) (g : Graded (Roll.L K F) L)

variable (b : Booth A L)


def toStable : H A (-1) ≃ₗ[K] StableHom R M U.syz :=
  (Along.odd b (g.period (Roll.period K F)) (g.mark (Roll.mark P))).trans
    (U.foldedStable P g)

def toExt : H A (-1) ≃ₗ[K] U.ExtOne :=
  (Along.shifted b (g.period (Roll.period K F)) (g.mark (Roll.mark P))).trans (U.hOne g)

theorem toStable_ext (x : H A (-1)) :
    U.toStable P g b x=U.extStable (K:=K) (U.toExt P g b x) := by
  let p := g.period (Roll.period K F)
  let m := g.mark (Roll.mark P)
  have e : p.project 1 (Along.shifted b p m x) = Along.odd b p m x :=
    (p.project 1).apply_symm_apply _
  change U.foldedStable P g (Along.odd b p m x)=U.extStable (K:=K) (U.hOne g (Along.shifted b p m x))
  rw [← e]
  exact U.foldedStable_project P g _

omit [IsScalarTower K S R] in
theorem toExt_apply (x : H A (-1)) :
    U.toExt P g b x = U.hOne g
      (multiply (cls L 2 (g.period (Roll.period K F)).x) (b.xi.onH (-1) x) rfl) := by
  rw [toExt,LinearEquiv.trans_apply,Along.shifted_apply]

omit [IsScalarTower K S R] in
theorem toExt_matrix (x : H A (-1)) (z : F.ZU K)
    (rep : b.xi.onH (-1) x = g.g (-1) ((Roll.classesU K F (i:=-1) rfl).q z)) :
    U.toExt P g b x=U.part (U.opposite.oddAct U (F.switchOdd z)) := by
  rw [toExt_apply,g.period_x,Roll.period_x,rep,←g.mul,Roll.multiplyEU,U.hOne_apply]
  exact U.ext_apply z

theorem toStable_matrix (x : H A (-1)) (z : F.ZU K)
    (rep : b.xi.onH (-1) x = g.g (-1) ((Roll.classesU K F (i:=-1) rfl).q z)) :
    U.toStable P g b x=(nulls R M U.syz).mkQ (U.oddAct U.opposite z) := by
  rw [toStable_ext,U.toExt_matrix P g b x z rep,U.extStable_matrix]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
