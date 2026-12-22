import HigherReconstruction.HHBarCharBiActualBalancedTopExtension
import HigherReconstruction.HHBarCharBiActualTopEnvelopePrimitiveLift

/-! The supplied middle values for the actual top primitive are the
ground primitive of the restriction at the original unit. No conclusion
about its differential is needed to construct this cochain. -/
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

def actualTopGroundPrimitiveCochain (n : ℕ) (m : ℤ)
    (ρ : (maps (actualTopEnvelopeModule F α hi n) N).X (m+1)) :
    (maps (actualTopEnvelopeModule F α hi n) N).X m :=
  extendActualTopMiddleCochain F α hi N n m
    (fun q => actualTopRestrictedPrimitive F α hi N n (show (m+1)+q=(m+q)+1 by omega) ρ)

theorem actualTopGroundPrimitiveCochain_reads (n : ℕ) (m : ℤ)
    (ρ : (maps (actualTopEnvelopeModule F α hi n) N).X (m+1))
    (q t : ℤ) (e : m+q=t) (w : (actualMiddleComplex D n).X q) :
    restrictActualTopEnvelopeCochain F α hi N n e
      (actualTopGroundPrimitiveCochain F α hi N n m ρ) w =
      actualTopRestrictedPrimitive F α hi N n (show (m+1)+q=t+1 by omega) ρ w := by
  cases e
  exact extendActualTopMiddleCochain_unitRead F α hi N n m q
    (fun j => actualTopRestrictedPrimitive F α hi N n (show (m+1)+j=(m+j)+1 by omega) ρ) w

#print axioms actualTopGroundPrimitiveCochain
#print axioms actualTopGroundPrimitiveCochain_reads
end HigherReconstruction.Characteristic.DiagonalBar
