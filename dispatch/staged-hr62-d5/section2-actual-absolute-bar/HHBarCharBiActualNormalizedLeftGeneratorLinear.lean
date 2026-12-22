import HigherReconstruction.HHBarCharBiActualNormalizedLeftAtom
import HigherReconstruction.HHBarCharBiActualNormalizedTopAtomExt

/-! The exact left-generator square on the original homogeneous top
carrier. This uses generation by the signed Finsupp atoms, before any
balance condition is known for the raw extension. The Koszul sign
is already in the exact left-atom equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalTensor FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ j, Function.Injective (α.f.app j))
variable (N : ModuleR (enveloped α hi).source)

theorem extendActualMiddleEnvelope_left_linear (n : ℕ) (p q u : ℤ)
    (f : ∀ j : ℤ, (actualMiddleComplex D n).X j →ₗ[k] (N.c ()).X (p+j))
    (y : B.c.X u) :
    (extendActualMiddleEnvelope F N n p (q+u) f).comp
        (actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteLeftSlot y)) =
      (N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) (actualAbsoluteLeftSlot y)).comp
        (extendActualMiddleEnvelope F N n p q f) := by
  apply actualTopWordValues_ext_normalizedAtoms D n q
  intro a c w hw e
  exact extendActualMiddleEnvelope_normalizedAtom_left F α hi N n p f a c w hw e y

#print axioms extendActualMiddleEnvelope_left_linear
end HigherReconstruction.Characteristic.DiagonalBar
