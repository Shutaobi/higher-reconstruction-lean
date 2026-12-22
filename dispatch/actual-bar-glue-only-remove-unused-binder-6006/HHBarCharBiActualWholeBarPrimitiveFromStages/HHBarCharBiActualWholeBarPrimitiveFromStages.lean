import HigherReconstruction.HHBarCharBiActualWholeLengthStageSequence
import HigherReconstruction.HHBarCharBiActualWholeLengthCochainGlue
import HigherReconstruction.HHBarCharBiActualWholeLengthBoundaryAgreement

/-! For the same original direct-sum two-ended bar, glue the constructed
length rows and read its boundary on a stage containing the input. This
proves existence of a primitive in this cochain complex, with the actual
target acyclicity hypothesis, without any comparison via augmentation. -/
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

theorem actualWholeBarCochain_primitive_of_acyclicTarget (m : ℤ)
    (f : (maps (F.bi.asModule α hi) N).X (m+1))
    (closed : (maps (F.bi.asModule α hi) N).d (m+1) f = 0)
    (acyclic : Acyclic (N.c ())) :
    ∃ h : (maps (F.bi.asModule α hi) N).X m, (maps (F.bi.asModule α hi) N).d m h = f := by
  obtain ⟨G,good,agree⟩ := actualWholeBarCochain_stageSequence F α hi N m f closed acyclic
  obtain ⟨h,atStage⟩ := actualWholeBarCochain_glueLengths F α hi N G agree
  refine ⟨h,?_⟩
  apply graded_ext
  intro X q t e x
  cases X
  obtain ⟨n,hx⟩ := algebraicBarLength_exhaustive_native D x
  exact (actualWholeBarCochain_boundary_agreesOnLength F α hi N n m (G n) h
    (atStage n) q t e x hx).trans (good n q t e x hx)

#print axioms actualWholeBarCochain_primitive_of_acyclicTarget
end HigherReconstruction.Characteristic.DiagonalBar
