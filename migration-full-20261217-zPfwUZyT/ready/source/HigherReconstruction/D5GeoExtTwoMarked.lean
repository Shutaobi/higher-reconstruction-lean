import HigherReconstruction.D5GeoExtTwoFree
import HigherReconstruction.D5GeoExtTwoActions

/-!
The fixed two-sided action on Ext² for an arbitrary R-algebra.
The final formula is the order check: a · v · b is dual to y ↦ b y a.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
set_option maxHeartbeats 310000

namespace Free
variable (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X]

set_option synthInstance.maxHeartbeats 95000
variable {K : Type u} [Field K] [Algebra K R] (D : Type u)
    [Ring D] [Algebra R D] [Algebra K D] [IsScalarTower K R D]

def action : FixedPhi.Actions K K D (Ext R D) :=
  actions (K:=K) (step R D) (step R (syz R D))

theorem action_left {a : D} {z : Module.End R (s₂ R D)}
    (h : Twice (step R D) (step R (syz R D)) (LinearMap.mulRight R a) z)
    (x : s₂ R D →ₗ[R] R) :
    (action (K:=K) R D).left a (cl (step R (syz R D)) x) =
      cl (step R (syz R D)) (x.comp z) :=
  actions_left (K:=K) _ _ h x

theorem action_right {a : D} {z : Module.End R (s₂ R D)}
    (h : Twice (step R D) (step R (syz R D)) (LinearMap.mulLeft R a) z)
    (x : s₂ R D →ₗ[R] R) :
    (action (K:=K) R D).right (cl (step R (syz R D)) x) a =
      cl (step R (syz R D)) (x.comp z) :=
  actions_right (K:=K) _ _ h x

theorem action_pair (a b : D) (v : Ext R D) :
    (action (K:=K) R D).left a ((action (K:=K) R D).right v b) =
      inducedBy R D ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) v :=
  (contra_comp (step R D) (step R (syz R D)) (LinearMap.mulLeft R b)
    (LinearMap.mulRight R a) v).symm


end Free

end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
