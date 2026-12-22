import HigherReconstruction.DiagonalBRTVStrictPresentedTaylorChain31
import HigherReconstruction.DiagonalBRTVStrictPresentedFrameReflect31
import HigherReconstruction.DiagonalBRTVStrictPresentedFrameLift31
import HigherReconstruction.PeifferCountExternal

/-! Compose an actual minimal-source map forward through a real strict dg
quasi-isomorphism. The displayed target frames, signs, and quasi tests
are the concrete originals. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.DiagonalTower
universe u v w w' x
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
  {X : Type x} {j : X → ℤ} {a : List X → Letters k X}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

def strictFramePost_toTarget31 (hf : Quasi f.f) (t : ToTarget j a g r) :
    ToTarget j a h s where
  f w := U.strictFrameLetters31 V f (t.f w)
  empty := by rw [t.empty,map_zero]
  grade w w₀ i hi := by
    have p : t.f w ∈ Fiber k g (degree j w) := fiber_iff.mpr (t.grade w w₀)
    exact fiber_iff.mp (U.strictFrameLetters_gradedFiber31 V f (degree j w) (t.f w) p) i hi
  chain := by
    rw [Taylor.post,LinearMap.comp_assoc,t.chain,← LinearMap.comp_assoc,
      ← U.strictFrameTaylor_chain31 V f,LinearMap.comp_assoc]
  qi n :=
    ⟨U.strictFramePost_cycle31 V f (t.qi n), U.strictFramePost_reflect31 V f hf (t.qi n),
      U.strictFramePost_onto31 V f hf (t.qi n)⟩

#print axioms strictFramePost_toTarget31
end HigherReconstruction.Characteristic.Unfold.Presented
