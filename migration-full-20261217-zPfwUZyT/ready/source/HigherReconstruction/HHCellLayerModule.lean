import HigherReconstruction.HHCellLayerLeft
import HigherReconstruction.HHCellBimodule

/-!
# The canonical enveloping algebra representation on the minimal layer

Coordinates are fixed by the actual unary Taylor map.  The transport
formula is part of the interface and does not hide a choice of bijection.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Layer
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone

universe u
variable {k R Q A B : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q) (t : Transition M N)
  (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (q : ℤ)


variable (hP : HHSemi.Presents P)

def envModule (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) :
    Module (Env k R) (Top k M.g q) :=
  Module.compHom (Top k M.g q)
    ((equiv P t hm q qi).symm.conjRingEquiv.toRingHom.comp (hP.envAlg (q+1)).toRingHom)

theorem action_eval (r : Env k R) (x : Top k M.g q) :
    letI := envModule P t hm q hP qi
    onH P t hm q (r • x) = hP.envAlg (q+1) r (onH P t hm q x) := by
  exact (equiv P t hm q qi).apply_symm_apply _

theorem envTower :
    letI := envModule P t hm q hP qi
    IsScalarTower k (Env k R) (Top k M.g q) := by
  letI := envModule P t hm q hP qi
  constructor
  intro c r x
  apply onH_injective P t hm qi q
  rw [action_eval P t hm qi q hP, map_smul, map_smul, action_eval P t hm qi q hP,
    LinearMap.smul_apply]

end HigherReconstruction.HHPrimitive.Layer
