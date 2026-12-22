import HigherReconstruction.D5GeoIWGround
import HigherReconstruction.D5GeoOddExtMarked

/-!
IW 4.3 is isolated on the usual Ext¹ presentation. The passage to
stable Hom uses R-linearity of the actual matrix comparison, not just
agreement of dimensions or of k-vector spaces.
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

open ResidueDual Odd
variable {D : Type u} [Ring D] [Algebra K D] [Algebra (O K) D] [IsScalarTower K (O K) D]
    (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)
    [IsLocalRing R] (res : Function.Surjective (algebraMap K (R ⧸ IsLocalRing.maximalIdeal R)))

set_option maxRecDepth 4500
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 110000

open Matlis

theorem allStable {T A X : Type u} [CommRing T] [AddCommGroup A] [Module T A]
    [AddCommGroup X] [Module T X] (x : StableHom T A X) :
    ∃ z : A →ₗ[T] X, descend z=x := (nulls T A X).mkQ_surjective x

theorem scalarStable {T A X : Type u} [CommRing T] [AddCommGroup A] [Module T A]
    [AddCommGroup X] [Module T X] (a : T) (z : A →ₗ[T] X) :
    descend ((algebraMap T (Module.End T X) a).comp z) = a • descend z :=
  (nulls T A X).mkQ.map_smul a z

def FourThree : Prop :=
  ∀ n (x : U.ExtOne), x ∈ layer (IsLocalRing.maximalIdeal R) U.ExtOne n → x=0

include φ in
omit [IsLocalRing R] in
theorem extStable_smul (a : R) (x : U.ExtOne) :
    U.extStable (K:=K) (a • x)=a • U.extStable (K:=K) x := by
  let e := φ
  let q := e (stableClass (algebraMap R (Module.End R M) a))
  let Y := (U.even K).transport e
  have first : (U.extActions Y).left q x = a • x := by
    obtain ⟨w,rfl⟩ := U.part_surj x
    exact (U.ext_left_marked e (algebraMap R (Module.End R M) a) w).trans
      (U.part.map_smul a w)
  have second (y : StableHom R M U.syz) : (U.stableActions Y).left q y = a • y := by
    obtain ⟨z,rfl⟩ := allStable (T:=R) (A:=M) (X:=U.syz) y
    have h0 := U.stable_left e (algebraMap R (Module.End R M) a) z
      (algebraMap R (Module.End R (Fin n → R)) a)
      (algebraMap R (Module.End R U.syz) a)
      (LinearMap.ext fun v => U.cover.p.map_smul a v)
      (LinearMap.ext fun w => (U.cover.i.map_smul a w).symm)
    have h1 : descend ((algebraMap R (Module.End R U.syz) a).comp z) = a • descend z :=
      scalarStable a z
    exact h0.trans h1
  exact (congrArg (U.extStable (K:=K)) first.symm).trans ((U.extStable_L Y q x).trans (second _))

include φ in
theorem stable_torsion (f : U.FourThree) (n : ℕ) (v : StableHom R M U.syz)
    (hv : v ∈ layer (IsLocalRing.maximalIdeal R) (StableHom R M U.syz) n) : v=0 := by
  obtain ⟨x,rfl⟩ := (U.extStable (K:=K)).surjective v
  rw [f n x (fun a ha => by
    apply (U.extStable (K:=K)).injective
    rw [U.extStable_smul φ,map_zero]
    exact hv a ha), map_zero]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
