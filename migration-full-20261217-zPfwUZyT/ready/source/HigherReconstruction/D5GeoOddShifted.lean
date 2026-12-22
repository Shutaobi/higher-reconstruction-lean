import HigherReconstruction.D5GeoOddActions
import HigherReconstruction.GUEven

/-!
The ordinary algebra on the dual side of IW is the actual stable
endomorphism algebra of the first syzygy. The induced identification is
rotation of the same even matrix factorization cycles.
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
set_option maxHeartbeats 245000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]

def rotateLinear (K : Type u) [Field K] [Algebra K S] (F : MF S h.w m n) :
    F.ZE K →ₗ[K] F.turn.ZE K where
  toFun := rotate
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotate_surj (K : Type u) [Field K] [Algebra K S] (F : MF S h.w m n) :
    Function.Surjective (rotateLinear K F) := by
  intro z
  refine ⟨⟨(z.val.2,z.val.1),?_⟩,Subtype.ext rfl⟩
  change F.e _=0
  exact congrArg Prod.swap (F.turn.e_z z)

theorem rotate_boundary (x : F.ZE K) :
    (∃ a : MF.U S n m, F.turn.d a=(rotate x).val) ↔
    ∃ b : MF.U S m n, F.d b=x.val := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.swap,congrArg Prod.swap ha⟩
  · rintro ⟨b,hb⟩
    exact ⟨b.swap,congrArg Prod.swap hb⟩

variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]
variable [IsScalarTower K S R]

def syzEven (K : Type u) [Field K] [Algebra K S] [Algebra K R] [IsScalarTower K S R] :
    F.Even K (Stable R U.syz) where
  classes := {
    q := (U.opposite.classes K).q.comp (rotateLinear K F)
    onto := (U.opposite.classes K).onto.comp (rotate_surj K F)
    zero := fun x => ((U.opposite.classes K).zero (rotate x)).trans (rotate_boundary x) }
  one := U.opposite.classes_one
  mul := fun x y => U.opposite.classes_mul (rotate x) (rotate y)

def shiftLinear (K : Type u) [Field K] [Algebra K S] [Algebra K R] [IsScalarTower K S R]
    [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] :
    Stable R M ≃ₗ[K] Stable R U.syz :=
  (U.classes K).equiv (U.syzEven K).classes

theorem shiftLinear_apply (x : F.ZE K) :
    U.shiftLinear K ((U.classes K).q x)=(U.syzEven K).classes.q x :=
  Classes.equiv_apply _ _ _

def shift (K : Type u) [Field K] [Algebra K S] [Algebra K R] [IsScalarTower K S R]
    [Module K M] [IsScalarTower K R M] [IsScalarTower K S M] :
    Stable R M ≃ₐ[K] Stable R U.syz :=
  AlgEquiv.ofLinearEquiv (U.shiftLinear K)
    (by rw [← U.classes_one (K:=K),U.shiftLinear_apply,(U.syzEven K).one])
    (by
      intro a b
      obtain ⟨x,rfl⟩ := (U.classes K).onto a
      obtain ⟨y,rfl⟩ := (U.classes K).onto b
      rw [← U.classes_mul,U.shiftLinear_apply,U.shiftLinear_apply,U.shiftLinear_apply,
        (U.syzEven K).mul])

theorem shift_apply (x : F.ZE K) :
    U.shift K (Ideal.Quotient.mk (freeIdeal R M) (U.act x)) =
    Ideal.Quotient.mk (freeIdeal R U.syz) (U.opposite.act (rotate x)) :=
  U.shiftLinear_apply x


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
