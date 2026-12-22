import HigherReconstruction.D5GeoOddKernel
import HigherReconstruction.D5GeoParityEquiv

/-! The stable Hom comparison is the one defined on maps of the
given presentation. Its left multiplier acts on the shifted target. -/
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

open Through

def rotate (z : F.ZE K) : F.turn.ZE K := by
  refine ⟨(z.val.2,z.val.1),?_⟩
  change F.turn.e _=0
  exact congrArg Prod.swap (F.e_z z)

theorem oddAct_left (z : F.ZE K) (x : F.ZU K) :
    U.oddAct V (F.zEU z x)=(V.act (rotate z)).comp (U.oddAct V x) := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [LinearMap.comp_apply,oddAct_on,oddAct_on,V.act_on]
  rfl

def oddLinear (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K N]
    [IsScalarTower K R N] [IsScalarTower K S N] :
    F.ZU K →ₗ[K] (M →ₗ[R] N) where
  toFun := U.oddAct V
  map_add' x y := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := U.e.onto v
    rw [LinearMap.add_apply,oddAct_on,oddAct_on,oddAct_on]
    exact map_add V.e.p _ _
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := U.e.onto v
    rw [LinearMap.smul_apply,oddAct_on,oddAct_on]
    exact V.e.p.map_smul_of_tower c _

def oddClasses (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K N]
    [IsScalarTower K R N] [IsScalarTower K S N] :
    Classes (F.chain K) (StableHom R M N) where
  q := ((nulls R M N).mkQ.restrictScalars K).comp (U.oddLinear V K)
  onto := by
    intro x
    obtain ⟨a,rfl⟩ := (nulls R M N).mkQ_surjective x
    obtain ⟨z,rfl⟩ := U.oddAct_onto V K a
    exact ⟨z,rfl⟩
  zero z := by
    change (nulls R M N).mkQ (U.oddAct V z)=0 ↔ ∃ a : MF.E S m n, F.e a=z.val
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,U.odd_exact V z]

variable [Algebra K R] [Module K N] [IsScalarTower K R N] [IsScalarTower K S N]

theorem odd_q (x : F.ZU K) :
    (U.oddClasses V K).q x=(nulls R M N).mkQ (U.oddAct V x) := rfl

theorem odd_left (z : F.ZE K) (x : F.ZU K) :
    (U.oddClasses V K).q (F.zEU z x) =
    (nulls R M N).mkQ ((V.act (rotate z)).comp (U.oddAct V x)) := by
  rw [odd_q,oddAct_left]

theorem odd_right (x : F.ZU K) (z : F.ZE K) :
    (U.oddClasses V K).q (F.zUE x z) =
    (nulls R M N).mkQ ((U.oddAct V x).comp (U.act z)) := by
  rw [odd_q,oddAct_right]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
