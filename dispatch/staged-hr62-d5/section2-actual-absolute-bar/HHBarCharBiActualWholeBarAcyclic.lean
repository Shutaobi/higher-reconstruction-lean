import HigherReconstruction.HHBarCharBiActualWholeBarPrimitiveFromStages

/-! The original bar primitive expressed as acyclicity of its literal
cochain carrier, with precisely the original target hypothesis. -/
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

theorem actualWholeBarCochains_acyclic_of_acyclicTarget (h : Acyclic (N.c ())) :
    Acyclic (maps (F.bi.asModule α hi) N) :=
  fun m z closed => actualWholeBarCochain_primitive_of_acyclicTarget F α hi N m z closed h

#print axioms actualWholeBarCochains_acyclic_of_acyclicTarget
end HigherReconstruction.Characteristic.DiagonalBar
