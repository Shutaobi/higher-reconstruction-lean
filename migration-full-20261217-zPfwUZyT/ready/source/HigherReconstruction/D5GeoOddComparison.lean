import HigherReconstruction.D5GeoOddNatural
import HigherReconstruction.D5GeoSuperModels
import HigherReconstruction.D5GeoBoothMark

/-!
On H¹ the representative in the unrolled model maps directly into
the ordinary Ext cokernel. Passing to the folded quotient gives
the same stable map as using the other component of that representative.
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

def hOne : H L 1 ≃ₗ[K] U.ExtOne :=
  (g.g 1).symm.trans ((Roll.classesU K F (i:=1) rfl).equiv (U.extClasses K))

omit [IsScalarTower K S R] in
theorem hOne_apply (x : F.ZU K) :
    U.hOne g (g.g 1 ((Roll.classesU K F (i:=1) rfl).q x)) = (U.extClasses K).q x := by
  rw [hOne,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Classes.equiv_apply]

omit [IsScalarTower K S R] in
theorem hOne_matrix (x : F.ZU K) :
    U.hOne g (g.g 1 ((Roll.classesU K F (i:=1) rfl).q x)) =
      U.part (U.opposite.oddAct U (F.switchOdd x)) := U.hOne_apply g x

def foldedStable :
    ((g.period (Roll.period K F)).folded (g.mark (Roll.mark P))).B ≃ₗ[K] StableHom R M U.syz :=
  (Roll.models P g).odd.equiv (U.oddClasses U.opposite K)

omit [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] in
theorem foldedStable_apply (x : F.ZU K) :
    U.foldedStable P g ((Roll.models P g).odd.q x)=(U.oddClasses U.opposite K).q x :=
  Classes.equiv_apply _ _ _

theorem foldedStable_project (x : H L 1) :
    U.foldedStable P g ((g.period (Roll.period K F)).project 1 x) =
      U.extStable (K:=K) (U.hOne g x) := by
  obtain ⟨a,rfl⟩ := (g.g 1).surjective x
  obtain ⟨z,rfl⟩ := (Roll.classesU K F (i:=1) rfl).onto a
  rw [U.hOne_apply,U.extStable_apply]
  exact U.foldedStable_apply P g z

omit [IsScalarTower K S R] in
theorem hOne_left (z : F.ZE K) (x : F.ZU K) :
    U.hOne g (multiply (g.g 0 ((Roll.classesE K F (i:=0) rfl).q z))
      (g.g 1 ((Roll.classesU K F (i:=1) rfl).q x)) rfl) =
    U.part ((U.act z).comp (U.opposite.oddAct U (F.switchOdd x))) := by
  rw [←g.mul,Roll.multiplyEU,U.hOne_apply,U.ext_left]

omit [IsScalarTower K S R] in
theorem hOne_right (x : F.ZU K) (z : F.ZE K) :
    U.hOne g (multiply (g.g 1 ((Roll.classesU K F (i:=1) rfl).q x))
      (g.g 0 ((Roll.classesE K F (i:=0) rfl).q z)) rfl) =
    U.part ((U.opposite.oddAct U (F.switchOdd x)).comp (U.opposite.act (rotate z))) := by
  rw [←g.mul,Roll.multiplyUE,U.hOne_apply,U.ext_right]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
