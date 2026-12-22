import HigherReconstruction.HHBarCharBiActualNormalizedRightGeneratorLinear
import HigherReconstruction.HHBarCharBiActualNormalizedLeftGeneratorLinear

/-! The degreewise raw extension defines a balanced cochain on the
original top module. Both generator checks are on its actual carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalTensor DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ j, Function.Injective (α.f.app j))
variable (N : ModuleR (enveloped α hi).source)

private def actualTopExtensionFamily (n : ℕ) (p : ℤ)
    (f : ∀ q : ℤ, (actualMiddleComplex D n).X q →ₗ[k] (N.c ()).X (p+q)) :
    Family (actualTopEnvelopeModule F α hi n) N p := fun X q _ e => by
  cases X
  rcases e with ⟨e⟩
  cases e
  exact extendActualMiddleEnvelope F N n p q f

def extendActualTopMiddleCochain (n : ℕ) (p : ℤ)
    (f : ∀ q : ℤ, (actualMiddleComplex D n).X q →ₗ[k] (N.c ()).X (p+q)) :
    (maps (actualTopEnvelopeModule F α hi n) N).X p := by
  refine ⟨actualTopExtensionFamily F α hi N n p f,?_⟩
  refine actualAbsolute_slots_respects α hi (actualTopExtensionFamily F α hi N n p f) ?_ ?_
  · intro q u s t m a b c e x v
    cases a
    cases b
    cases c
    exact LinearMap.congr_fun (extendActualMiddleEnvelope_right_linear F α hi N n p q u f x) v
  · intro q u s t m a b c e y v
    cases a
    cases b
    cases c
    exact LinearMap.congr_fun (extendActualMiddleEnvelope_left_linear F α hi N n p q u f y) v

theorem extendActualTopMiddleCochain_unitRead (n : ℕ) (p q : ℤ)
    (f : ∀ s : ℤ, (actualMiddleComplex D n).X s →ₗ[k] (N.c ()).X (p+s))
    (w : (actualMiddleComplex D n).X q) :
    restrictActualTopEnvelopeCochain F α hi N n (rfl : p+q=p+q)
      (extendActualTopMiddleCochain F α hi N n p f) w = f q w :=
  extendActualMiddleEnvelope_unitRead F α hi N n p q f w

#print axioms extendActualTopMiddleCochain
#print axioms extendActualTopMiddleCochain_unitRead
end HigherReconstruction.Characteristic.DiagonalBar
