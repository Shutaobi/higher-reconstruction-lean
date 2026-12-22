import HigherReconstruction.D5GeoExtTwoDegree

/-!
Every lift of an endomorphism through two syzygies prolongs to the free
module in degree two. Its action on cycles agrees there with the pullback
on the explicit Ext² quotient, independently of the choices.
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
set_option synthInstance.maxSize 4096

theorem lift_two (z : Module.End R (s₂ R X)) :
    ∃ t : Module.End R (p₂ R X),
      (aug R (s₂ R X)).comp t=z.comp (aug R (s₂ R X)) :=
  Module.projective_lifting_property _ _ (onto R (s₂ R X))

theorem degreeTwo_natural {a : Module.End R X} {z : Module.End R (s₂ R X)}
    (h : Twice (step R X) (step R (syz R X)) a z)
    (t : Module.End R (p₂ R X))
    (lifted : (aug R (s₂ R X)).comp t=z.comp (aug R (s₂ R X)))
    (x : s₂ R X →ₗ[R] R) :
    ∃ w : Z2 R X, w.val=(cycle R X x).val.comp t ∧
      inducedBy R X a (classes R X (cycle R X x)) = classes R X w := by
  refine ⟨cycle R X (x.comp z), LinearMap.ext fun v => ?_, ?_⟩
  · exact congrArg x (LinearMap.congr_fun lifted v).symm
  · rw [classes_apply,inducedBy_apply R X h,classes_apply]


end Free

end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
