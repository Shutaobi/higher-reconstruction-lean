import HigherReconstruction.D5GeoIWCorollary
import HigherReconstruction.D5GeoIWLocal

/-! The cited comparisons, with the actual Ext² group and the actual
reduced dual endomorphism quotient. In particular no arbitrary
bimodule or comparison with periodic odd cohomology occurs as input. -/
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

def ReducedDual : Prop :=
  Function.Surjective (U.dualQ φ Q) ∧
  (∀ z, U.dualQ φ Q z=0 ↔ ∃ n : ℕ, Killed ((IsLocalRing.maximalIdeal R)^n) z) ∧
  (letI := reducedScalars φ Q
   ∀ a : R, algebraMap R D a=U.dualQ φ Q (algebraMap R (Stable R U.syz) a))

theorem reducedDual (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (time : Q.q (φ (algebraMap R (Stable R M) t))=algebraMap (O K) D PowerSeries.X) :
    U.ReducedDual φ Q :=
  ⟨U.dualQ_onto φ Q,U.dualQ_kernel φ Q t ht time,U.reduced_on_shift φ Q⟩

abbrev AR := U.ReducedDual φ Q → U.ThreeSeven φ Q

variable (i : U.ThreeSeven φ Q) (j : LocalDuality φ Q res)

theorem paired (a b : B) (v : StableHom R M U.syz) :
    letI := reducedScalars φ Q
    let Y := U.stableActions ((U.even K).transport φ)
    i.iw (Y.left a (Y.right v b)) =
      ExtTwo.Free.inducedBy R D
        ((LinearMap.mulLeft R (Q.q b)).comp (LinearMap.mulRight R (Q.q a))) (i.iw v) := by
  letI := reducedScalars φ Q
  dsimp only
  rw [U.iw_post φ Q i,U.iw_pre φ Q i,extAction_pair]

theorem paired_local (a b : B) (v : StableHom R M U.syz) :
    let Y := U.stableActions ((U.even K).transport φ)
    let C := supportChart φ Q res
    j.ld (i.iw (Y.left a (Y.right v b))) =
      ((j.ld (i.iw v)).comp (C.lhs (Q.q b))).comp (C.rhs (Q.q a)) := by
  dsimp only
  rw [U.iw_post φ Q i,U.iw_pre φ Q i,ld_left φ Q res j,ld_right φ Q res j]

def byCitations (f : U.FourThree) (h : U.ReducedDual φ Q)
    (ar : U.AR φ Q) (du : LocalDuality φ Q res) : U.IWInput φ Q res where
  iw43 := U.stable_torsion φ f
  D := ExtTarget φ Q
  ext := extAction φ Q
  iw := (ar h).iw
  iw_onto := (ar h).onto
  iw_ker := (ar h).ker
  iw_left := U.iw_post φ Q (ar h)
  iw_right := U.iw_pre φ Q (ar h)
  E := du.E
  seed := du.seed
  ld := du.ld
  ld_left := ld_left φ Q res du
  ld_right := ld_right φ Q res du


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
