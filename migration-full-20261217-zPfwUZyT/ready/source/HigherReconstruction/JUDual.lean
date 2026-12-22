import HigherReconstruction.JUSpace

/-!
Stacks 0AAK, at i=1 with normalized dualizing complex R[3].
The source here is the actual m-adic completion of Ext²_R(D,R).
Naturality is needed only on the two indicated multiplications.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
  [IsScalarTower k (O k) D] (φ : Stable R M ≃ₐ[k] B) (Q : Parameter k B D)
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (H : Matlis.Hull.Witness k R)

namespace CompletedLD

attribute [local instance] dualModule dualTower

/-- Named external input. Its use presupposes the normalized dualizing complex R[3]
and the identification of the displayed Čech model with H¹ of the prescribed support. -/
structure Input where
  duality : Target φ Q ≃ₗ[R] Dual φ Q res H
  right : letI := reducedScalars φ Q
          ∀ (a : D) (v : Target φ Q),
            duality (inducedCompleted R D (maximalIdeal R) (LinearMap.mulRight R a) v) =
              (duality v).comp ((supportChart φ Q res).rhs a)
  left : letI := reducedScalars φ Q
         ∀ (a : D) (v : Target φ Q),
           duality (inducedCompleted R D (maximalIdeal R) (LinearMap.mulLeft R a) v) =
             (duality v).comp ((supportChart φ Q res).lhs a)

namespace Input
variable [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
  {φ Q res H} (d : Input φ Q res H)

def forget : LD φ Q res H where
  duality := ((compare φ Q).trans d.duality).restrictScalars k
  right := by
    letI := reducedScalars φ Q
    intro a v
    change d.duality (compare φ Q _) = (d.duality (compare φ Q v)).comp _
    rw [compare_natural φ Q]
    exact d.right a _
  left := by
    letI := reducedScalars φ Q
    intro a v
    change d.duality (compare φ Q _) = (d.duality (compare φ Q v)).comp _
    rw [compare_natural φ Q]
    exact d.left a _

def localInput : LocalDuality φ Q res := d.forget.calculated

theorem local_formula (v : ExtTarget φ Q) :
    d.localInput.ld v = d.duality (AdicCompletion.of (maximalIdeal R) (ExtTarget φ Q) v) := rfl

theorem local_seed : d.localInput.seed = H.seed := rfl

#print axioms forget
#print axioms localInput
#print axioms local_formula
#print axioms local_seed
end Input
end CompletedLD
end HigherReconstruction.PeifferBar.Adjoined.Modifying
