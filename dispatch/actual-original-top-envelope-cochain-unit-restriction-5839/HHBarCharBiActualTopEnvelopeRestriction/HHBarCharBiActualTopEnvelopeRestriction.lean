import HigherReconstruction.HHBarCharBiActualTopEnvelopeModule
import HigherReconstruction.HHBarCharBiMiddleGeneratorRestriction

/-! Restrict a genuine top enveloping cochain to the original unit
generator. This uses the actual differential on each side. -/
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

theorem actualEnvelopeUnitGenerator_val (n : ℕ) (q : ℤ) (w : (actualMiddleComplex D n).X q) :
    (frameActualMiddleAt D F.unit n q w).val =
      letter (F.encode 0 B.u) * w.val * letter (θ g 1 (F.encode 0 B.u)) := calc
  _ = letter F.unit.e * w.val * letter F.unit.e := by rw [frameActualMiddleAt_val,unitFrame_apply]
  _ = letter F.unit.e * w.val * letter (θ g 1 F.unit.e) := by rw [F.unit.theta]
  _ = _ := rfl

variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q)) (N : ModuleR (enveloped α hi).source)

def restrictActualTopEnvelopeCochain (n : ℕ) {p q t : ℤ} (e : p+q=t)
    (f : (maps (actualTopEnvelopeModule F α hi n) N).X p) :
    (actualMiddleComplex D n).X q →ₗ[k] (N.c ()).X t :=
  (f.val () q t ⟨e⟩).comp ((actualMiddleGeneratorChain D F.unit n).app q)

theorem restrictActualTopEnvelopeCochain_commutator (n : ℕ) {p q t : ℤ} (e : p+q=t)
    (f : (maps (actualTopEnvelopeModule F α hi n) N).X p)
    (w : (actualMiddleComplex D n).X q) :
    restrictActualTopEnvelopeCochain F α hi N n (shifted e)
      ((maps (actualTopEnvelopeModule F α hi n) N).d p f) w =
      (N.c ()).d t (restrictActualTopEnvelopeCochain F α hi N n e f w) -
        twist p (restrictActualTopEnvelopeCochain F α hi N n (by omega) f
          ((actualMiddleComplex D n).d q w)) := by
  let J := actualMiddleGeneratorChain D F.unit n
  let M := actualTopEnvelopeModule F α hi n
  have hJ : (M.c ()).d q (J.app q w) =
      J.app (q+1) ((actualMiddleComplex D n).d q w) := J.comm q w
  change ((maps M N).d p f).val () q (t+1) ⟨shifted e⟩ (J.app q w) =
    (N.c ()).d t (f.val () q t ⟨e⟩ (J.app q w)) -
      twist p (f.val () (q+1) (t+1) ⟨by omega⟩ (J.app (q+1) ((actualMiddleComplex D n).d q w)))
  exact (maps_d f () e (J.app q w)).trans
    (congrArg (fun x : (M.c ()).X (q+1) =>
      (N.c ()).d t (f.val () q t ⟨e⟩ (J.app q w)) -
        twist p (f.val () (q+1) (t+1) ⟨by omega⟩ x)) hJ)

#print axioms actualEnvelopeUnitGenerator_val
#print axioms restrictActualTopEnvelopeCochain_commutator
end HigherReconstruction.Characteristic.DiagonalBar
