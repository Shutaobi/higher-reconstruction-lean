import HigherReconstruction.HHBarCharBiActualTopEnvelopeUniqueness
import HigherReconstruction.HHBarCharBiActualTopRestrictedPrimitive

/-! An actual balanced lift of the original middle primitive is already
a boundary primitive on the same top module. This does not assert that
the lift exists. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} {A I : Type v} [Field k] [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q)) (N : ModuleR (enveloped α hi).source)

theorem actualTopEnvelopeBoundary_of_primitiveLift (n : ℕ) (m : ℤ)
    (f : (maps (actualTopEnvelopeModule F α hi n) N).X (m+1))
    (closed : (maps (actualTopEnvelopeModule F α hi n) N).d (m+1) f = 0)
    (acyclic : Acyclic (N.c ()))
    (h : (maps (actualTopEnvelopeModule F α hi n) N).X m)
    (reads : ∀ (q t : ℤ) (e : m+q=t) (w : (actualMiddleComplex D n).X q),
      restrictActualTopEnvelopeCochain F α hi N n e h w =
        actualTopRestrictedPrimitive F α hi N n (show (m+1)+q=t+1 by omega) f w) :
    (maps (actualTopEnvelopeModule F α hi n) N).d m h = f := by
  apply actualTopEnvelopeCochain_ext_unit F α hi N n
  intro q t e w
  have ht : t=m+q+1 := by omega
  subst t
  have hd := restrictActualTopEnvelopeCochain_commutator F α hi N n (rfl : m+q=m+q) h w
  rw [reads q (m+q) rfl w,reads (q+1) (m+q+1) (by omega) ((actualMiddleComplex D n).d q w)] at hd
  exact hd.trans (by
    simpa only [add_sub_cancel_right] using
      actualTopRestrictedPrimitive_commutator F α hi N n
        (show (m+1)+q=(m+q)+1 by omega) f closed acyclic w)

#print axioms actualTopEnvelopeBoundary_of_primitiveLift
end HigherReconstruction.Characteristic.DiagonalBar
