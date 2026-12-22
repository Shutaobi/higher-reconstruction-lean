import HigherReconstruction.PeifferNodeReflection

/-! # An elementary cancellation criterion for the two reflected variables -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

structure Axes : Prop where
  inj : Function.Injective (r.a * ·)
  regular : ∀ x y, r.a*x = r.b*y → r.a ∣ y

end Reflection

open PowerSeries

theorem axes (k : Type u) [Field k] : (reflection k).Axes where
  inj := X_mul_injective
  regular := by
    intro x y h
    change X*x = C X*y at h
    change X ∣ y
    have g := congrArg constantCoeff h
    rw [map_mul,map_mul,constantCoeff_X,zero_mul,constantCoeff_C] at g
    exact X_dvd_iff.mpr (X_mul_cancel (g.symm.trans (mul_zero _).symm))

#print axioms axes
end HigherReconstruction.ResidueDual.Node
