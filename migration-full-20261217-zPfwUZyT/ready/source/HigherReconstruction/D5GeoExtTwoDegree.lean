import HigherReconstruction.D5GeoExtTwoCycles

/-!
The canonical resolution. The degree-two cycle condition is literal
precomposition with d₃, and the kernel is precisely precomposition
with d₂. No projective dimension or boundedness assertion is used.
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


abbrev Z2 := Degree.Cycles (step R (s₂ R X)) (aug R (s₃ R X))

theorem cycle_iff (a : p₂ R X →ₗ[R] R) :
    a ∈ Z2 R X ↔ ∀ y : p₃ R X, a (d R (s₂ R X) y)=0 :=
  Degree.cycle_iff _ _ a

abbrev cycle := Degree.cycle (step R (s₂ R X)) (aug R (s₃ R X))

theorem cycle_onto : Function.Surjective (cycle R X) :=
  Degree.cycle_onto _ _ (onto R (s₃ R X))

abbrev classes := Degree.classes (step R (syz R X)) (step R (s₂ R X))
  (aug R (s₃ R X)) (onto R (s₃ R X))

theorem classes_apply (a : s₂ R X →ₗ[R] R) :
    classes R X (cycle R X a) = cl (step R (syz R X)) a :=
  Degree.classes_apply _ _ _ _ a

theorem classes_onto : Function.Surjective (classes R X) :=
  Degree.classes_onto _ _ _ _

theorem classes_zero (x : Z2 R X) :
    classes R X x=0 ↔ ∃ b : p₁ R X →ₗ[R] R, b.comp (d R (syz R X))=x.val :=
  Degree.classes_zero _ _ _ _ x

abbrev degreeTwo := Degree.degreeTwo (step R (syz R X)) (step R (s₂ R X))
  (aug R (s₃ R X)) (onto R (s₃ R X))

end Free

end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
