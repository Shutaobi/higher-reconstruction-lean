import HigherReconstruction.HHBarCharBiActualWholeLengthCorrection
import HigherReconstruction.HHBarCharBiActualTopGroundPrimitiveCochain

/-! At one original length step the top-lift input is supplied by the
unit-framed ground primitive of the actual residual. The previous-length
hypothesis and the two original conclusions of the correction are unchanged. -/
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

theorem actualWholeBarCochain_correctLength_fromPrior (n : ℕ) (m : ℤ)
    (f : (maps (F.bi.asModule α hi) N).X (m+1))
    (closed : (maps (F.bi.asModule α hi) N).d (m+1) f=0)
    (acyclic : Acyclic (N.c ())) (h : (maps (F.bi.asModule α hi) N).X m)
    (prior : ∀ (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q),
      x.val ∈ upperWords k A (n+1) →
        f.val () q t ⟨e⟩ x = ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x) :
    ∃ h' : (maps (F.bi.asModule α hi) N).X m,
      (∀ (q t : ℤ) (e : m+q=t) (x : (bar D).X q), x.val ∈ upperWords k A (n+1) →
        h'.val () q t ⟨e⟩ x = h.val () q t ⟨e⟩ x) ∧
      (∀ (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q), x.val ∈ upperWords k A (n+2) →
        ((maps (F.bi.asModule α hi) N).d m h').val () q t ⟨e⟩ x = f.val () q t ⟨e⟩ x) := by
  let ρ := actualTopFromBarCochain F α hi N n (f-(maps (F.bi.asModule α hi) N).d m h)
  exact actualWholeBarCochain_correctLength F α hi N n m f closed acyclic h prior
    (actualTopGroundPrimitiveCochain F α hi N n m ρ)
    (actualTopGroundPrimitiveCochain_reads F α hi N n m ρ)

#print axioms actualWholeBarCochain_correctLength_fromPrior
end HigherReconstruction.Characteristic.DiagonalBar
