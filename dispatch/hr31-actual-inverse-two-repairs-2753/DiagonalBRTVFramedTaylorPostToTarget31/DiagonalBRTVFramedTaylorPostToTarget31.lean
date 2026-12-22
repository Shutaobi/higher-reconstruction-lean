import HigherReconstruction.DiagonalBRTVFramedTaylorReflect31
import HigherReconstruction.DiagonalBRTVFramedTaylorLift31
import HigherReconstruction.PeifferCountExternal

/-! Use a possibly non-strict actual bar arrow whose unary part is a
quasi-isomorphism on the original dg frames; all composition and
boundary transport are internal. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.DiagonalTower
universe u v w w' x
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  {a : List A → Letters k B}
  {X : Type x} {j : X → ℤ} {t : List X → Letters k X}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 130000

def framedTaylorPost_toTarget31 (ga : Graded g h a)
    (ca : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a))
    (hf : Quasi (U.framedTaylorChain31 V ga ca)) (b : ToTarget j t g r) : ToTarget j t h s where
  f := composeTaylorArrays31 a b.f
  empty := composeTaylorArrays_nil31 a b.f
  grade := composeTaylorArrays_grade31 b.grade ga
  chain := composeTaylorArrays_chain31 b.chain ca
  qi n :=
    ⟨framedTaylorPost_cycle31 ga ca (b.qi n), U.framedTaylorPost_reflect31 V ga ca hf (b.qi n),
      U.framedTaylorPost_onto31 V ga ca hf (b.qi n)⟩

#print axioms framedTaylorPost_toTarget31
end HigherReconstruction.Characteristic.Unfold.Presented
