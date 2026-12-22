import HigherReconstruction.HHBarCharBiActualNormalizedSlotNaturality

/-! The original right-generator formula indexes the new outside tensor
by the old tensor degree plus the right letter degree.  The full-cell
read indexes it by the new two outside degrees.  Changing this internal
witness does not change the value in the same target degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open DiagonalDGA DiagonalRight DiagonalTower DiagonalTensor DiagonalOrdinary
  FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {b : I → P k I}
variable {α : Morphism (RingHom.id k) A (ordinaryAlgebra b)}
variable {hi : ∀ n, Function.Injective (α.f.app n)}
variable (N : ModuleR (enveloped α hi).source) (p : ℤ)

theorem actualNormalizedSlotValue_right_tensorWitness {s t r u q d d' : ℤ}
    (h : s+(t+u)+r=q+u) (e : (t+u)+r=d) (e' : (t+u)+r=d')
    (z : (N.c ()).X (p+s)) (c : A.c.X t) (a : A.c.X r) (x : A.c.X u) :
    actualNormalizedSlotValue N p h e z (A.m rfl c x) a =
      actualNormalizedSlotValue N p h e' z (A.m rfl c x) a := by
  cases e
  cases e'
  rfl

#print axioms actualNormalizedSlotValue_right_tensorWitness
end HigherReconstruction.Characteristic.DiagonalBar
